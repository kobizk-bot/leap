# Stateful layer: part 1 (physical half) and the pure physical `Engine` frame lemma

This file is the second half of the Milestone 2 paper plan of the [stateful layer plan](stateful-layer-plan.md) (paired with [stateful-layer-rep.md](stateful-layer-rep.md), which gives parts 2 to 4 of `Rep` and `RepFailed`). It contains:
1. **Findings at the top (§0):** the three Rust-verified facts at frozen `origin/main` `5871502385` (`kernel/` = `fd7185ea7f`) that determine the exact minimal premises of the pure physical `Engine` frame lemma (where Rust checks handles itself and where a purely syntactic range invariant is required).
2. **Part 1, physical half (§1):** exact Lean text of `RepPhys`, `RepPhysFailed`, `TermsPhysOK`, `TermNamesIn`, `EnvNamesIn`, handle-to-tree denotation (`StructLevel`, `StructExpr`, `DenotesName`, `DenotesLevel`, `DenotesTerm`), the agreed interface `ArenasExtend` and `Denotes.mono` / `Denotes.restrict`, and the growth/rewind lemmas.
3. **Exhaustive term-store operation inventory (§2):** every term-store mutator called by `nbe::Engine`, `nbe::diagnostic`, `check::Checker`, and `error::Error::import`, with the exact Rust lines that check its arguments and its named Lean frame lemma.
4. **Paper proof of the pure physical `Engine` & `Checker` frame lemma (§3):** down to named lemmas, for **every outcome** (including panic-free `Err` runs and non-poisoning refused queries), with **no** premise on `EnvOK`, `StoreInv`, or `Context` resolution semantics.
5. **Worker forks (§4):** the same lemma on a worker's fork (`base_len > 0`) and its exact role in Milestone 4 (`Error::attach` → `Error::import`).

Existing Lean definitions and theorems are cited with their file and line on proof trunk `4a07cef17c` under `kernel/verification/refinement/`. Rust references are to the frozen `kernel/src` at `fd7185ea7f` (where `Store::for_context` at `nbe.rs:878-885` checks `generation.is_some_and(|g| g != context.generation)`).

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4. Sections 1 to 3 give the source proof design. Names such as `DenotesTerm.total_of_wf` and `engine_phys_frame` label obligations in that design. For the generated worker and query runs use the declarations and dependencies in §4.1.

---

## 0. Findings (where handle checks stop, and the exact minimal premises)

1. **Finding F1 — Core evaluation already preserves `out.t = en.t` unconditionally; all `Engine` term-store writes live in `export_level`, `quote`/`read_back`, `diagnostic::verdict` (the `Err` path), and `native::verify`.**
   - The evaluator mutual fixpoint preserves `en.t`. In `Layered/Nbe/Physical/EngineTermsFrame.lean`, `terms_from_core` projects `output.t = input.t` from `evaluator_keeps_terms` for a component of `Proof.Core.functions`. Use these projections for `eval`, `infer`, `whnf`, `conv_types` and `sort_level`. Compose the term frames through the loops in `check_telescope` and `check_value`.
   - The only term-store mutators in `nbe.rs` (outside `#[cfg(test)]`) are `Engine::export_level` (`nbe.rs:3096-3105`, calling `self.t.level`) and `Engine::quote` / `Engine::read_back` (`nbe.rs:6582-6641, 6859-6862`, calling `export_level`, `t.node`, `t.constant`, `t.app`).
   - **Diagnostic verdicts.** The result-valued wrappers in `nbe.rs:6655-6862` pass the evaluator result to `diagnostic::verdict` (`nbe/diagnostic.rs:349-367`). The Boolean `is_level_zero` at `nbe.rs:6803` calls `level_eq` directly. On `Err(Fail)` (when `wanted` is `None`), `verdict` calls `engine.take_failure()` (`nbe.rs:2060`) → `exception` → `build_diagnostic` → `diagnostic_term` / `diagnostic_expr` (`nbe/diagnostic.rs:143-347`) and `engine.quote`, which additionally call `engine.t.instantiate_levels` (`:176`) and `engine.t.subst_many` (`:178`). The call `error.attach(&mut engine.t, engine.env)` (`nbe/diagnostic.rs:363`, `error.rs:240-298, 347`) auto-reborrows `&Terms` immutably (reading through `terms.unpack(e)` at `error.rs:274`) and writes only into a fresh private `Terms::new()`, so `attach` leaves `engine.t` untouched.
   - **Native authorization (`native::authorized` / `verify`, `native.rs:134-207`):** called from `parse/query.rs:95`, `check.rs:50`, and `native.rs:154` (`record`), outside `Engine`/`Checker`. `verify` constructs `Engine::without_native` (`nbe.rs:1959`) on `std::mem::take(t)`, builds schema terms directly on `verifier.en.t` (`native.rs:201, 450-509, 1996`), and then calls `t.rewind(checkpoint)` (`:205`) to restore the original arena lengths — handled in Step 6 (`native_verify_frameP`).

2. **Finding F2 — `StoreOK ∧ LevelArenaWF ∧ InstOK` needs one 1-line syntactic store premise (`StoreStrIn`), not `StoreInv`.**
   - `Storage` (`scope_backend.rs:592-613`) holds 16-byte `PackedNode` records (`packed`) with side arenas `extra`, `level_args`, `wide_masks`, `nats`, `strs`, and `free_bounds` (plus `free_tail` / `free_tail_base` for unfrozen saturated nodes), read through `Storage::unpack` (`:1266`), `Storage::view_node` (`:1306`), and `Storage::meta_at` (`:1378`). `Storage::construct` (`scope_backend.rs:2516-2522`) checks `levels_before(&node, levels.len())` (`:2517`), and `Storage::node` checks `children_before(&node, self.packed.len())` and indexes `meta_at` (panicking on out-of-bounds). `verified_level_store::intern` (`verified_level_store.rs:23-43`) checks `fits(node, length)` (`:15`, called at `:25`). Therefore `t.node`, `t.level`, `t.constant`, `t.app`, `t.apps`, `t.free_variable`, `t.abstract_free`, and `t.abstract_range` can never corrupt `StoreOK ∧ LevelArenaWF ∧ InstOK` on a bad handle: a bad handle returns `None`/panics (`Result.fail`) before mutation.
   - **Unchecked boundary 1 (`Val::Str(e)` → `subst_many`):** `Engine::quote` returns `Ok(e)` directly on `Val::Str(e)` (`nbe.rs:6590`) without checking `e < en.t.node_len()`. In `diagnostic_expr` (`nbe/diagnostic.rs:156, 162, 178`), quoted values are pushed into `values` and passed to `engine.t.subst_many(e, &values)`. `Storage::set_arguments` (`scope_backend.rs:1879-1885`) writes `self.values = values` **without** checking that every element of `values` is `< self.packed.len()`. An out-of-range `Val::Str(e)` could therefore break `StoreOK.values` (`ValuesOK`, `Layered/Terms/Store.lean:85-86`) even if `subst_many` never indexes that slot.
     - **Minimal syntactic premise:** `StoreStrIn en.s en.t.scope` (`∀ v e, en.s.vals[v] = Val::Str(e) → e.val < arenaLen en.t.scope.packed`). This holds trivially for `Store::default()`, requires zero `StoreInv`, and is preserved by every `Engine` method because `Val::Str(e)` is constructed only at `nbe.rs:3380` when evaluating `Node::Str(_)` at an existing cell `e < t.node_len()`.
   - **Unchecked boundary 2 (`Terms::instantiate_levels`):** `Terms::instantiate_levels(e, &params, &levels)` (`term.rs:350-420`) stores `levels` into `self.instance_levels` without checking unused elements of `levels`, while `InstOK` (`Layered/Check/InstantiationInvariant.lean:63-65`) requires `List.Forall₂ (LvlEval (arenaCell t.u.levels)) t.instance_levels.val vals`. In `diagnostic_expr` (`nbe/diagnostic.rs:173-176`), every element of `levels` is first returned by `engine.export_level(*level)`, which guarantees `l.val < arenaLen t.u.levels` and hence `LvlEval` under `LevelArenaWF` — so `diagnostic_expr` needs no extra premise. Direct callers of `instantiate_levels` (in `inductive.rs` and `quotient.rs`) pass handles already in `t.u.levels`, matching `instantiate_levels_ok` (`Layered/Check/Instantiate.lean:1080-1088`).
   - **Unchecked boundary 3 (`Checker` locals):** `Checker::bind` (`check.rs:281-316`) and `Checker::telescope` (`:322-338`) pass `self.en.locals[i].0` and `values` into `abstract_range`/`node`/`subst_many`, so `EnginePhysOK` includes `LocalsIn en.locals en.t.scope` (every local's type and optional value handle is `< arenaLen en.t.scope.packed`).

3. **Finding F3 — `TermNamesIn` is unchecked by internal builders (`t.node`, `t.level`), so preserving it requires purely syntactic name-range and physical-table invariants (`StoreNamesIn`, `EnvRows`, `EnvNamesIn`, `NameKeysOK`, `KnownNamesIn`, `ContextNamesIn`, `ParamsNamesIn`), with zero `EnvOK`/`StoreInv` premises.**
   - Only the public builders `Input::level` (`parse.rs:787-792`) and `Input::node` (`:794-799`) assert `(name as usize) < self.name_count()`. Internal calls to `t.level` (`Univ::Param(p)`), `t.node` (`Node::Const(n, _)`, `Node::Proj(n, _, _)`), and `t.constant` do **not** check `name < env.names.len()`.
   - Every `Name` inserted into `en.t` by `Engine`, `nbe::diagnostic`, `Checker`, or `native::Verifier` comes from one of five sources:
     1. `Engine::export_level` (`nbe.rs:3096-3105`): `Univ::Param(p)` from `en.s.u.levels[l]`.
     2. `Engine::quote` (`nbe.rs:6620-6630`): `Node::Proj(n, i, se)` and `Node::Const(n, &levels)` from `Head::Proj` / `Head::Const` in `en.s.vals`.
     3. `diagnostic_term` (`nbe/diagnostic.rs:190-193`): `Node::Proj(name, index, value)` from `DiagnosticExpr::Projection(_, name, _)`, which originated from a `Node::Proj` in `en.t.scope`.
     4. `Checker::named_const` (`check.rs:470-475`) and `Engine::known` / `Engine::new` (`nbe.rs:1210-1272, 1884-1913`): `n` comes from `en.known` (initialized via `Known::new(env, context)`), `synthetic::require(env, context, text)` (which at `Context::LIVE` reads `env.name_map().get(text)`, `synthetic.rs:99-123`!), or `env.get(n)?` (which reads `checking_cache.dense_decls` when a worker snapshot has one).
     5. `native::Verifier` (`native.rs:194-203, 450-490, 1980-2000`): `n` comes from `Known::new(env, context)`, `env.decls()`, or `Closure::of(t, env, n)` (all keys/names of `env.decls` or `env.name_map`).
   - `subst_many`, `abstract_free`, `abstract_range`, and `instantiate_levels` only copy `Name` handles already present in `t.scope` and `t.u.levels`.
   - Therefore, preserving `TermNamesIn` across every `Engine`, `Checker`, and `native::authorized` call (including live-context queries/quotients and cached worker snapshots!) requires **only** the pure physical/syntactic invariants already in `RepPhysFailed` (`EnvRows en.env rows`, `EnvNamesIn rows (arenaLen en.env.names)`, `NameKeysOK en.env`) plus `StoreNamesIn`, `KnownNamesIn en.known`, `ContextNamesIn`, and `ParamsNamesIn` — with **zero `EnvOK`, zero `StoreInv`, and zero semantic `Context` resolution**.

---

## 1. Part 1, physical half (exact Lean text)

### 1.1 Existing trunk predicates reused verbatim (`4a07cef17c`)

| Predicate | Trunk location (`kernel/verification/refinement/`) | What it states |
|---|---|---|
| `arenaLen`, `arenaCell`, `strToUTF8?`, `NameKeyDenotes` | `src/LeapRefinement/Decode.lean:28-65` | Arena length/lookup through `Arena.try_get`, exact UTF-8 decoding, structural `NameKey` decoding into `Lean.Name`. |
| `InMemoryArenaWF`, `ArenaExtends`, `RawTerm`, `RawTermDenotes` | `src/LeapRefinement/Terms/Arena.lean:37-51, 483-532` | In-memory arena well-formedness (`flat = none`), cell-preserving extension, raw syntax tree decoding. |
| `LevelArenaWF` | `src/LeapRefinement/Levels/Store.lean:24-27` | `InMemoryArenaWF L ∧ LevelArenaEarlier L ∧ arenaCell L 0 = some .Zero`. |
| `ArenasOK`, `TermStoreOK` | `layered/Layered/Terms/Meta.lean:22-47` | Ported at re-pin to packed `Storage` (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`, `free_tail`, `free_tail_base`; `Storage::unpack` / `meta_at` / `view_node`): every node unpacks and decodes, exact `Meta`, non-polymorphic ⇒ closed levels, all node level handles `< arenaLen L`. |
| `FreeNamesOK`, `AbstractOK`, `SubstOK`, `BlockOK`, `ValuesOK`, `StoreOK` | `layered/Layered/Terms/Store.lean:53-95` | Full `scope_backend::Storage` invariant: `TermStoreOK` plus all five caches (`free_names`, `abstract_cache`, `subst_cache`, `block_cache`, `values`) and `TermHints.min_id` lower bound (`scope_backend.rs:618-628`). |
| `InstOK` | `layered/Layered/Check/InstantiationInvariant.lean:63-65` | `Terms.instantiated` memo agrees with `instance_params` / `instance_levels` (every `l ∈ instance_levels` satisfies `LvlEval`). |
| `NameTablesOK` | `layered/Layered/Check/InternName.lean:88-95` | Parallel `names`/`name_keys`, root `""`/`.Root` at `0`, `name_map` sound, `name_intern` inverse of `name_keys`, display texts exact. The session carries `compactNone` separately. |
| `NameKeysOK` | `layered/Layered/Session/Core.lean:21-28` | `NameTablesOK`, strict parent ordering `p.val < i`, valid UTF-8 on every `.Str`, fixed spellings mapped in `name_map`. |
| `EnvRows`, `TermClosed`, `EnvOK` | `layered/Layered/Check/EnvInvariant.lean:65-100` | `decls` lookup agrees with `rows` and optional `checking_cache`; `EnvOK` adds closedness, inductive result levels, constructor field bounds, reserved-name safety. |
| `InputUnpacked` | `layered/Layered/Check/InputPrefix.lean` | `flat = none` on all trimmed arenas/maps (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`, `levels`, `map`, `names`, `name_keys`, `name_map`, `name_intern`, `decls`). |
| `TermsPrefix`, `NamesPrefix` | `layered/Layered/Session/Reach.lean:137-139`, `layered/Layered/Check/EnvTransaction.lean:140-141` | List-prefix (`<+:`) of `arenaVals` for `(packed, extra, level_args, wide_masks, nats, strs, free_bounds, u.levels)` (with `Storage::unpack` preserved on every prior node index) and `(names, name_keys)`. |

### 1.2 New Milestone 2 definitions: `TermsPhysOK`, `TermNamesIn`, `EnvNamesIn`, `RepPhys`, `RepPhysFailed`

```lean
/-- Full physical invariant of `term::Terms`, all caches included (field table §3). -/
structure TermsPhysOK (t : term.Terms) : Prop where
  store  : StoreOK t.u.levels t.scope       -- Layered/Terms/Store.lean:89
  levels : LevelArenaWF t.u.levels          -- LeapRefinement/Levels/Store.lean:24
  inst   : InstOK t                         -- Layered/Check/InstantiationInvariant.lean:63

/-- Every `Name` handle occurring in a universe level node is below `nLen`. -/
def UnivNamesIn (nLen : Nat) : level_ast.Univ → Prop
  | .Param p => p.val < nLen
  | _        => True

/-- Every `Name` handle occurring in an expression node is below `nLen`. -/
def NodeNamesIn (nLen : Nat) : expr_ast.Node → Prop
  | .Const n _  => n.val < nLen
  | .Proj n _ _ => n.val < nLen
  | _           => True

structure TermNamesIn (t : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  levels : ∀ i u, arenaCell t.u.levels i = some u → UnivNamesIn (arenaLen names) u
  nodes : ∀ i n, termCell t.scope i = some n → NodeNamesIn (arenaLen names) n

def DeclNamesIn (nLen : Nat) (d : env.Decl) : Prop :=
  d.«name».val < nLen ∧
  (∀ p ∈ d.params.val, p.val < nLen) ∧
  match d.kind with
  | .Inductive _ _ ctors _ _ _ all _ _ =>
      (∀ c ∈ ctors.val, c.val < nLen) ∧ (∀ a ∈ all.val, a.val < nLen)
  | .Constructor parent _ _ => parent.val < nLen
  | .Recursor _ _ _ _ rules _ ind =>
      ind.val < nLen ∧ ∀ r ∈ rules.val, r.ctor.val < nLen
  | _ => True

def EnvNamesIn (rows : U32 → Option env.Decl) (nLen : Nat) : Prop :=
  ∀ n d, rows n = some d → DeclNamesIn nLen d

def DeclHandlesIn (t : term.Terms) (d : env.Decl) : Prop :=
  d.ty.val < termLen t.scope ∧
  match d.kind with
  | .Definition vh _ => vh.val < termLen t.scope
  | .Inductive _ _ _ _ _ _ _ res idx =>
      res.val < arenaLen t.u.levels ∧ idx.val < arenaLen t.u.levels
  | .Recursor _ _ _ _ rules _ _ =>
      ∀ r ∈ rules.val, r.rhs.val < termLen t.scope
  | _ => True

def EnvHandlesIn (t : term.Terms) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → DeclHandlesIn t d

def QuotKindValid (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d str, rows n = some d → d.kind = .Quot str → (quotKindOfStr? str).isSome

def Unleased (s : parse.Input) : Prop :=
  s.env.decls_ledger.holders.val = [] ∧
  s.env.names_ledger.holders.val = [] ∧
  s.env.names.leases = 0#usize ∧
  s.env.name_keys.leases = 0#usize ∧
  s.t.scope.packed.leases = 0#usize ∧
  s.t.scope.extra.leases = 0#usize ∧
  s.t.scope.level_args.leases = 0#usize ∧
  s.t.scope.wide_masks.leases = 0#usize ∧
  s.t.scope.nats.leases = 0#usize ∧
  s.t.scope.strs.leases = 0#usize ∧
  s.t.scope.free_bounds.leases = 0#usize ∧
  s.t.scope.hints.heads.leases = 0#usize ∧
  s.t.scope.hints.previous.leases = 0#usize ∧
  s.t.u.levels.leases = 0#usize ∧
  s.t.u.map.leases = 0#usize ∧
  s.env.saved_decls_undo = 0#usize

structure RepPhysFailed (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unpacked : InputUnpacked s
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  hintBasesUnpacked : (alloc.sync.Arc.deref s.t.scope.hints.heads.base).flat = none ∧
    (alloc.sync.Arc.deref s.t.scope.hints.previous.base).flat = none
  compactNone : s.env.compact_name_intern = none
  unleased : Unleased s
  depsTail : MemoTailClear s.dependencies

structure RepPhys (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  core : RepPhysFailed s rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE rows
```

`envNames` bounds name handles stored in rows. `envHandles` bounds the expression and universe handles in those same rows. `compactNone` lets string and numeric interning use the name tables. `depsTail` prevents an unallocated dependency from reading as marked when the memo grows. At a public session boundary `freshBase` fixes the packed hints and base length, and `unleased` accounts for the outstanding saves and leases. When a reserved signature builds its expected type, `Storage.find_hinted_src` uses the packed, extra, level-argument, natural and string arenas. On a legal cursor, `Interner.get_U32_src` needs only the returning run. On a miss, `DeclareNodeP.lean` applies `TermHints.insert_src` on the legal suffix after the push. The `PairU32U32` decoder rules out a returning page read for either hint map. `trim_pass` visits neither hint interner. Each producer of `RepPhysFailed` must establish the field through its own construction or preservation of the hints. A worker fork uses the base length of its own frozen prefix (§4).

*Note on `stateful-layer-rep.md`:* `RepPhys` and `RepPhysFailed` match the 2-argument interface `RepPhys s g.rows` and `RepPhysFailed s g.rows` used in `stateful-layer-rep.md:25,33,49`. `ViewsIdle s g.marks.length` takes the mark count `g.marks.length` and sits alongside `RepMarks` / `Rep` / `RepFailed` (see our cross-check note on `stateful-layer-rep.md`). In `JobOK.closed`, keeping `TermClosed s.t e` (`Check/EnvInvariant.lean:80`) is right because `Layered/Nbe` consumes `TermClosed` directly, and under `RepPhysFailed` it implies `∃ tm, DenotesTerm s e tm ∧ tm.freeBound = 0` by `DenotesTerm.total_of_wf` below.

### 1.3 Handle-to-tree denotation (`DenotesName`, `DenotesLevel`, `DenotesTerm`) and the `ArenasExtend` / `Denotes.mono` interface

These structural trees are completely handle-free and independent of `K`'s declaration/row types:

```lean
/-- Handle-free structural universe level tree (parameter names resolved to `Lean.Name`). -/
inductive StructLevel where
  | zero
  | param (name : Lean.Name)
  | succ  (a : StructLevel)
  | max   (a b : StructLevel)
  | imax  (a b : StructLevel)
  deriving DecidableEq

/-- Handle-free structural expression tree (names resolved to `Lean.Name`, levels to `StructLevel`). -/
inductive StructExpr where
  | bound  (idx : Nat)
  | free   (fv : Nat)
  | sort   (l : StructLevel)
  | const  (name : Lean.Name) (us : List StructLevel)
  | app    (f a : StructExpr)
  | lam    (ty body : StructExpr)
  | pi     (ty body : StructExpr)
  | letE   (ty val body : StructExpr)
  | proj   (structName : Lean.Name) (fieldIdx : Nat) (s : StructExpr)
  | natLit (n : Nat)
  | strLit (s : String)
  deriving DecidableEq

/-- Handle `n` denotes `nm : Lean.Name` in `s.env.name_keys`. -/
def DenotesName (s : parse.Input) (n : U32) (nm : Lean.Name) : Prop :=
  NameKeyDenotes (arenaCell s.env.name_keys) n nm           -- LeapRefinement/Decode.lean:57

/-- Handle `l` denotes `u : StructLevel` in `s.t.u.levels` and `s.env.name_keys`. -/
inductive DenotesLevel (s : parse.Input) : U32 → StructLevel → Prop where
  | zero  {l} : arenaCell s.t.u.levels l.val = some .Zero → DenotesLevel s l .zero
  | param {l p nm} : arenaCell s.t.u.levels l.val = some (.Param p) → DenotesName s p nm →
      DenotesLevel s l (.param nm)
  | succ  {l a u} : arenaCell s.t.u.levels l.val = some (.Succ a) → DenotesLevel s a u →
      DenotesLevel s l (.succ u)
  | max   {l a b u v} : arenaCell s.t.u.levels l.val = some (.Max a b) →
      DenotesLevel s a u → DenotesLevel s b v → DenotesLevel s l (.max u v)
  | imax  {l a b u v} : arenaCell s.t.u.levels l.val = some (.IMax a b) →
      DenotesLevel s a u → DenotesLevel s b v → DenotesLevel s l (.imax u v)

/-- Handle `e` denotes `tm : StructExpr` in `s.t.scope` (via `storageUnpack`), `s.t.u.levels`, and `s.env.name_keys`. -/
inductive DenotesTerm (s : parse.Input) : U32 → StructExpr → Prop where
  | bound  {e i} : storageUnpack s.t.scope e.val = some (.Bound i) → DenotesTerm s e (.bound i.val)
  | free   {e v} : storageUnpack s.t.scope e.val = some (.Free v) → DenotesTerm s e (.free v.val)
  | sort   {e l u} : storageUnpack s.t.scope e.val = some (.«Sort» l) → DenotesLevel s l u →
      DenotesTerm s e (.sort u)
  | const  {e n us nm ls} : storageUnpack s.t.scope e.val = some (.Const n us) →
      DenotesName s n nm → List.Forall₂ (DenotesLevel s) (UniverseArgs.toList us) ls →
      DenotesTerm s e (.const nm ls)
  | app    {e f a tf ta} : storageUnpack s.t.scope e.val = some (.App f a) →
      DenotesTerm s f tf → DenotesTerm s a ta → DenotesTerm s e (.app tf ta)
  | lam    {e t b tt tb} : storageUnpack s.t.scope e.val = some (.Lam t b) →
      DenotesTerm s t tt → DenotesTerm s b tb → DenotesTerm s e (.lam tt tb)
  | pi     {e t b tt tb} : storageUnpack s.t.scope e.val = some (.Pi t b) →
      DenotesTerm s t tt → DenotesTerm s b tb → DenotesTerm s e (.pi tt tb)
  | letE   {e t v b tt tv tb} : storageUnpack s.t.scope e.val = some (.Let t v b) →
      DenotesTerm s t tt → DenotesTerm s v tv → DenotesTerm s b tb → DenotesTerm s e (.letE tt tv tb)
  | proj   {e n i a nm ta} : storageUnpack s.t.scope e.val = some (.Proj n i a) →
      DenotesName s n nm → DenotesTerm s a ta → DenotesTerm s e (.proj nm i.val ta)
  | natLit {e n} : storageUnpack s.t.scope e.val = some (.Nat n) → DenotesTerm s e (.natLit n.val)
  | strLit {e str} : storageUnpack s.t.scope e.val = some (.Str str) → DenotesTerm s e (.strLit str)

/-- Cell-level monotonicity of term storage (`Storage::unpack` / `Storage::meta_at`, covering the
7 packed arenas `packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds` at
frozen `fd7185ea7f`; Flag 2b-1). -/
def TermCellsExtend (t₀ t : term.Terms) : Prop :=
  (∀ i n, storageUnpack t₀.scope i = some n → storageUnpack t.scope i = some n) ∧
  (∀ i m, storageMetaAt t₀.scope i = some m → storageMetaAt t.scope i = some m)

/-- Agreed interface with `stateful-layer-rep.md` (Flag 2b-1): prefix on `arenaVals` plus
cell-level monotonicity on `TermCellsExtend` and `u.levels`/`env.names`/`env.name_keys` (so
`Denotes.mono` and `ArenasExtend.{refl, trans}` hold without `InMemoryArenaWF` premises, and survive
flat-backed M6 bases). -/
def ArenasExtend (s₀ s : parse.Input) : Prop :=
  TermsPrefix s₀.t s.t ∧ NamesPrefix s₀.env s.env ∧
  TermCellsExtend s₀.t s.t ∧
  ArenaExtends s₀.t.u.levels s.t.u.levels ∧
  ArenaExtends s₀.env.names s.env.names ∧
  ArenaExtends s₀.env.name_keys s.env.name_keys
```

### 1.4 Named denotation, growth, and rewind lemmas (paper proofs)

1. **`ArenasExtend.refl`, `ArenasExtend.trans`, `ArenasExtend.of_prefix`:**
   - `ArenasExtend.refl` and `ArenasExtend.trans` are premise-free, from `List.IsPrefix.{refl, trans}` and `ArenaExtends.{refl, trans}` (and `TermCellsExtend.{refl, trans}`).
   - Under `InMemoryArenaWF` on `s₀` and `s`, `TermsPrefix s₀.t s.t ∧ NamesPrefix s₀.env s.env` yields the `TermCellsExtend` and `ArenaExtends` halves via `arenaCell_eq_arenaVals_get?` across all 10 backing arenas (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`, `u.levels`, `names`, `name_keys`), so `RepMarks.{chain, nameChain}` (kept as `arenaVals` prefixes) lifts to `ArenasExtend` using `MarkOK.phys`.
2. **`DenotesName.functional`, `DenotesLevel.functional`, `DenotesTerm.functional`:**
   - Structural induction on the first derivation; each constructor's `arenaCell` equation fixes the node tag and child handles uniquely (same pattern as `RawTermDenotes.functional`, `LeapRefinement/Terms/Arena.lean:533`).
3. **`DenotesName.inj` (distinct interned handles denote distinct `Lean.Name`s):**
   - Given `NameKeysOK s.env`, `DenotesName s n₁ nm`, and `DenotesName s n₂ nm`, induction on `nm`: at `.anonymous`, `NameTablesOK` gives `internGet s.env .Root = ok (some n₁)` and `ok (some n₂)`, so `n₁ = n₂`; at `.str p str` / `.num p k`, IH gives `p₁ = p₂`, exact UTF-8 roundtrip (`strToUTF8?` injective on `Str`) gives the same `NameKey`, and `NameTablesOK` (`intern_name` invertibility, `Check/InternName.lean:92-93`) forces `n₁ = n₂`.
4. **`DenotesName.total_of_wf`, `DenotesLevel.total_of_wf`, `DenotesTerm.total_of_wf`:**
   - `DenotesName.total_of_wf`: strong induction on `n.val < arenaLen s.env.name_keys` using `NameKeysOK.{strParent, numParent, utf8}` (`Session/Core.lean:23-25`).
   - `DenotesLevel.total_of_wf`: strong induction on `l.val < arenaLen s.t.u.levels` using `LevelArenaWF.earlier`, `TermNamesIn.levels`, and `DenotesName.total_of_wf`.
   - `DenotesTerm.total_of_wf`: from `StoreOK.terms.decodes` (`Layered/Terms/Meta.lean:29`), obtain `RawTermDenotes (storageUnpack s.t.scope) e raw`; structural induction on `RawTermDenotes` using `ArenasOK.levelsIn` (`:35`), `TermNamesIn.nodes`, `DenotesName.total_of_wf`, and `DenotesLevel.total_of_wf`.
5. **`Denotes.mono` (agreed interface with `stateful-layer-rep.md`, Flag 2b-1):**
   - Comprises `DenotesName.mono`, `DenotesLevel.mono`, `DenotesTerm.mono`: from `ArenasExtend s₀ s` alone (no `InMemoryArenaWF` premise), every `DenotesName`/`DenotesLevel`/`DenotesTerm` derivation at `s₀` lifts verbatim to `s` by structural induction using the cell-level conjuncts of `ArenasExtend` (`TermCellsExtend`, `ArenaExtends` on `u.levels` and `name_keys`).
6. **`Denotes.restrict` (rollback/rewind reflection):**
   - Assuming `ArenasExtend s₀ s`, `RepPhysFailed s₀ rows₀`, and `RepPhysFailed s rows`:
     - For `n.val < arenaLen s₀.env.name_keys`, `DenotesName s n nm → DenotesName s₀ n nm` by `denotes_restrict` (`Session/Names.lean:37-43`).
     - For `l.val < arenaLen s₀.t.u.levels`, `DenotesLevel s l u → DenotesLevel s₀ l u` by `DenotesLevel.total_of_wf` at `s₀`, lifted to `s` by `DenotesLevel.mono`, and unified by `DenotesLevel.functional`!
     - For `e.val < arenaLen s₀.t.scope.packed`, `DenotesTerm s e tm → DenotesTerm s₀ e tm` by the same 3-line argument (`DenotesTerm.total_of_wf` at `s₀` → `DenotesTerm.mono` → `DenotesTerm.functional`).
7. **Growth & rewind lemmas for `RepPhysFailed`:** (Because `FunsExternal.lean` defines `alloc.sync.Arc.get_mut _ a := ok (some a, fun o => o.getD a)` as a proof device, `ArcBaseGetMutLaw` is a proved theorem rather than a premise, and every operation below — reaching only expect-guarded `arc_exclusive_mut` or branch-confluent `env.rs:635` / `storage.rs:224` — stays on `Kernel.Funs` and applies to real returning executions via the generator's proved body-to-source transfer under `CursorContractsOK q` in [host-interface.md](host-interface.md); non-confluent branching `Arc::get_mut` and capacity readers outside these rows stay body-level.)
   - `terms_new_phys_ok` (`L/Stateful/ErrorImport.lean`; `term.rs:140-142`): a fresh `Terms` has `TermsPhysOK` and `TermNamesIn` for any name arena: empty `Storage`, `[Zero]` in `Universes`, empty `instantiated` / `instance_params` / `instance_levels`.
   - `terms_freeze_phys_frame` (`L/Stateful/Phys.lean`; `term.rs:171-174`, `scope_backend.rs:2636-2652`): `freeze` flushes `free_tail` into `free_bounds` and moves each arena's tail into its base without changing `storageUnpack`, `meta_at`, or `arenaCell`; it preserves `TermsPhysOK` and `TermNamesIn`, keeps the values of the term arenas (`TermArenasEq`) and of the level arena, and leaves the free tail empty.
   - `terms_rewind_phys_frame` (`L/Stateful/Phys.lean`; `term.rs:181-191`, `scope_backend.rs:2733-2791`, `parse/transaction.rs:585-586`): from `TermsPhysOK` at the checkpointed `t₀` and at the terms `t` before the rewind, `TermNamesIn t₀ names`, `TermsPrefix t₀ t`, the bound `t.scope.base_len ≤ termLen t₀.scope`, and the checkpoint and rewind equations, it gives `TermsPhysOK t'`, `TermNamesIn t' names`, `TermArenasEq t'.scope t₀.scope` and the level values of `t₀`. Its store part is `terms_rewind_store_frame`, which covers the cut of `free_bounds` at its prefix below `cp.packed` (`free_bounds_prefix_below`), the hint index (`clear_local` at the fork base, otherwise `clear_all_if_above` or a newest-first `pop`) and the emptied `instantiated`; `TermNamesIn` at `t'` then follows from `TermNamesIn` at `t₀` because the cells are equal. The bound on the base length holds because an owner keeps `base_len` at `0` and a worker's is fixed at its fork, before `t₀`. At a rollback the name arena is the mark's by its values, not only its length: `rollback_env_restores_rows` (next item) gives `arenaVals e'.names = arenaVals m.inpC.env.names`.
   - `NameKeysOK.strName` and `NameKeysOK.numName` (`L/Session/Names.lean`): interning a string or numeric component keeps `NameKeysOK` and `compact_name_intern = none`, from `compact_name_intern = none`, a parent below `arenaLen ev.name_keys` and, for a string, valid UTF-8. `rollback_env_restores_rows` (`L/Stateful/Marks.lean`): from `RepPhysFailed`, `RepMarks` at the innermost mark `m` and a successful `env.rollback_transaction` to `m.cp.names`, the environment has `EnvRows` over `m`'s rows, `NameKeysOK`, `EnvNamesIn`, and the exact `arenaVals` of both `names` and `name_keys` of `m.inpC`. `rep_phys_rollback` combines it with the terms' rewind (`rollback_terms_frame`) and the backing facts into `RepPhys s' m.rowsC` and `ArenasExtend` in both directions between `m.inpC` and `s'`.
   - `rep_phys_strName`, `rep_phys_numName`, `rep_phys_level`, `rep_phys_node` (`L/Stateful/Marks.lean`; `parse.rs:786-806`): each builder gives `RepPhysFailed s' rows`, `ArenasExtend s s'`, the returned handle in range, and `RepPhys` after when it held before (`TermNamesIn` and `EnvNamesIn` are monotone in `arenaLen names`). `str_name`/`num_name` take `DenotesName` of the prefix (and valid UTF-8 for a string) and give `DenotesName` of the result. `level` (`parse.rs:794-799`) asserts `name < name_count()` on `Univ::Param` before calling `t.level`, which is the premise `UnivNamesIn` and gives `TermNamesIn.levels`; `node` (`parse.rs:801-806`) asserts `name < name_count()` on `Node::Const`/`Node::Proj` before calling `t.node`, which is the premise `NodeNamesIn` and gives `TermNamesIn.nodes`; both leave the environment unchanged.

---

## 2. Exhaustive inventory of term-store operations called by `Engine`, `Checker`, `native::Verifier`, and `Error::import`

Every mutating call to `term::Terms` reachable on leap's typed path from `nbe.rs`, `nbe/diagnostic.rs`, `check.rs`, `parse/query.rs`, `builtins.rs`, `native.rs`, `inductive.rs`, `error.rs`, `parse.rs`, and `parse/transaction.rs` at frozen `fd7185ea7f` (excluding the one-shot export reader's mutators in `parse.rs:878-1557`: `import_node_with_hints`, `import_const_with_hints`, `import_app`, `import_pi`, `import_lam`, `reserve`, `clear_hints`, and `rewind_nodes`). Every row below (including callers reaching expect-guarded `arc_exclusive_mut` via `Interner::insert`, `Arena::{freeze,truncate,drain_from}`, or `TermHints::insert`, and branch-confluent `Base::append`) stays on `Kernel.Funs` with no `ArcBaseGetMutLaw` premise (`ArcBaseGetMutLaw` is a theorem about `FunsExternal.lean`'s proof-device definition of `alloc.sync.Arc.get_mut`), and applies to real returning runs through the generator's proved transfer from generated bodies under [host-interface.md](host-interface.md)'s reply contracts. Note that the trunk's `Layered/Terms` lemmas (`terms_node_store_ok`, `app_store_ok`, `apps_store_ok`, `terms_subst_many_ok`, `instantiate_levels_ok`, ported at re-pin to `Storage::unpack`/`meta_at`) take child/argument denotation (`RawOfNode` / `RawTermDenotes` / `LvlEval`) as premises rather than deriving it from Rust's runtime bounds checks; each `*_phys_frame` wrapper below therefore takes **in-range child/argument handles** as an explicit premise and discharges `RawOfNode` / `RawTermDenotes` / `LvlEval` via `StoreOK.terms.decodes` (`Layered/Terms/Meta.lean:29`) and `LevelArenaWF` (`LeapRefinement/Levels/Store.lean:24`).

| Operation | Call sites (`fd7185ea7f`) | Arguments checked by Rust before mutation | Arguments **not** checked by Rust | Named Lean frame lemma (premises → preserves `TermsPhysOK ∧ TermNamesIn ∧ TermsPrefix`) |
|---|---|---|---|---|
| `Terms::level` (`term.rs:249, 471`) | `Engine::export_level` (`nbe.rs:3096-3105`), `Importer::level` (`error.rs:486`, calling `target.u.level`), `builtins.rs` | `Succ`/`Max`/`IMax` children checked by `verified_level_store::fits` (`verified_level_store.rs:15`, called in `intern` at `:25`). | `Univ::Param(p)`: `p < env.names.len()` not checked. | `terms_level_phys_frame`: takes children `< arenaLen t.u.levels` and `UnivNamesIn nLen node`; wraps `universes_level_spec` (`LeapRefinement/Levels/Store.lean`), `InstOK` monotone under level extension, plus `TermNamesIn`. |
| `Terms::succ` / `max` / `imax` / `param_levels` / `subst_level` (`term.rs:256-265, 425, 483-506`) | `native::verify` (`native.rs:201` `succ`), `builtins.rs`, `inductive.rs`, `quotient.rs` | `fits` inside `intern` (`verified_level_store.rs:15, 25`); `make_max`/`make_imax` index `source[a]`, `source[b]` (OOB panics). | `param_levels(ps)`: `p ∈ ps` not checked against `env.names.len()`. | `terms_level_ops_phys_frame`: takes level args `< arenaLen t.u.levels` (and `∀ p ∈ ps, p.val < nLen` for `param_levels`); wraps `make_max_spec`, `make_imax_spec`, `subst_level_spec` (`LeapRefinement/Levels/Store.lean`). |
| `Terms::node` (`term.rs:193`, `scope_backend.rs:2516-2522`) | `Engine::quote` (`nbe.rs:6587-6623`), `diagnostic_expr` (`nbe/diagnostic.rs:160`), `diagnostic_term` (`:192`), `Checker::local` (`check.rs:247`), `Checker::bind` (`:281`), `native::Verifier` (`native.rs:450, 478, 481, 495, 499, 504, 509, 1996`: `Free`/`Nat`/`Sort`/`Pi`/`Lam`), `Importer::expr` (`error.rs:534`) | `Expr` children checked by `children_before` and `meta_at`; `Level` children checked by `levels_before` (`scope_backend.rs:2517`). `Node::Free(v)` routes to `free_variable`. | `Node::Const(n, _)` and `Node::Proj(n, _, _)`: `n < env.names.len()` not checked. | `terms_node_phys_frame`: takes `Expr` children `< arenaLen t.scope.packed` (discharging `RawOfNode` via `StoreOK.terms.decodes`), `Level` children `< arenaLen t.u.levels`, and `NodeNamesIn nLen node`; wraps `terms_node_store_ok` (`Layered/Terms/Abstract.lean:18`), `InstOK` monotone under node extension, plus `TermNamesIn`. |
| `Terms::constant` (`term.rs:284`) | `Engine::quote` (`nbe.rs:6629`), `Checker::named_const` (`check.rs:470`), `native::Verifier::c`/`c1` (`native.rs:453, 458`), `Importer::expr` (`error.rs:523`, `Node::Const` arm) | Calls `Terms::node(Node::Const(n, us))`: `us` levels checked by `levels_before` (`scope_backend.rs:2517`). | `n < env.names.len()` not checked. | `terms_constant_phys_frame`: takes `∀ l ∈ us, l.val < arenaLen t.u.levels` and `n.val < nLen`; wraps `constant_store_ok` (`Layered/Terms/StoreBuilders.lean:73`) + `TermNamesIn`. |
| `Terms::app`, `Terms::apps` (`term.rs:269-278`) | `Engine::quote` (`nbe.rs:6636`), `diagnostic_term` (`nbe/diagnostic.rs:188`), `native::Verifier::app` (`native.rs:461`), `builtins.rs`, `inductive.rs` | Calls `Terms::node(Node::App(..))`: `f`, `a` checked by `children_before`. | None (no new `Name` handles). | `terms_app_phys_frame`, `terms_apps_phys_frame`: take `f` and `args` `< arenaLen t.scope.packed` (discharging `RawTermDenotes` via `decodes`); wrap `app_store_ok`, `apps_store_ok` (`Layered/Terms/StoreBuilders.lean:17, 61`); `TermNamesIn` preserved unconditionally. |
| `Terms::abstract_free` (`term.rs:297-304`) | `Checker::bind` (`check.rs:281`), `native::Verifier::{lam, pi}` (`native.rs:503, 508`) | Indexes `meta_at(e)`, then `Storage::close` (`scope_backend.rs:1900`) calls `Storage::node` on existing subterms. | None (copies existing `Name` handles from `t.scope`). | `terms_abstract_free_phys_frame`: takes `e.val < arenaLen t.scope.packed`; wraps `abstract_free_ok` (`Layered/Terms/Abstract.lean:47`); `TermNamesIn` preserved unconditionally. |
| `Terms::abstract_range` (`term.rs:306-348`) | `Checker::bind` (`check.rs:281`) | Indexes `meta_at(e)` and `unpack(e)`; builds via `t.node`. | None (copies existing `Name` handles from `t.scope`). | `terms_abstract_range_phys_frame`: takes `e.val < arenaLen t.scope.packed`; wraps `abstract_range_ok` (`Layered/Terms/AbstractRange.lean:391`); `TermNamesIn` preserved unconditionally. |
| `Terms::subst`, `Terms::subst_many` (`term.rs:288-295`, `scope_backend.rs:1879-1897`) | `diagnostic_expr` (`nbe/diagnostic.rs:178`), `Checker::telescope` (`check.rs:322`), `parse/query.rs:125, 132-133, 142` | Indexes `meta_at(e)`; `single` checks via `Storage::node`. | **`values` in `subst_many`:** `set_arguments` (`scope_backend.rs:1879-1885`) copies `values` into `self.values` **without** checking that every `v ∈ values` is `< packed.len()`. | `terms_subst_many_phys_frame`: takes `e` and every `v ∈ values` `< arenaLen t.scope.packed` (discharging `RawTermDenotes` / `ValuesOK` via `decodes`); wraps `terms_subst_many_ok` (`Layered/Terms/Substitute.lean:290`); `TermNamesIn` preserved unconditionally. |
| `Terms::instantiate_levels` (`term.rs:350-420`) | `diagnostic_expr` (`nbe/diagnostic.rs:176`), `inductive.rs`, `quotient.rs:278` | Indexes `meta_at(e)` and `unpack(e)`; checks `ps.len() == us.len()` in `subst_level`. | **`us` in `instantiate_levels`:** stored into `self.instance_levels` without checking unused slots. | `terms_instantiate_levels_phys_frame`: takes `e.val < arenaLen t.scope.packed` and `∀ l ∈ us, l.val < arenaLen t.u.levels` (yielding `vals` with `List.Forall₂ LvlEval` under `LevelArenaWF`); wraps `instantiate_levels_ok` (`Layered/Check/Instantiate.lean:1080`); `TermNamesIn` preserved unconditionally. |
| `Terms::freeze` (`term.rs:171-174`) | `parse.rs:2757`, `parse/transaction.rs:515, 585` | Refuses whenever leased (`scope_backend.rs:2636-2652`, `term.rs:461`). | None. | `terms_freeze_phys_frame` (§1.4): keeps `storageUnpack`, `meta_at`, and `arenaCell` identical, preserving `TermsPhysOK` and `TermNamesIn`, with the values of the term arenas (`TermArenasEq`) and of the level arena kept and the free tail left empty. |
| `Terms::fork_leased`, `Terms::retire` (`term.rs:144-160`) | `parse.rs:2558, 2599, 2615, 2828, 2836, 2893` | `fork_leased` requires frozen arenas/interners (`free_tail` flushed); `retire` decrements lease counts (`scope_backend.rs:2654-2706`). | None. | `terms_fork_leased_phys_frame`, `terms_retire_phys_frame`: fork has identical `storageUnpack`/`arenaVals`, cleared caches (`InstOK` trivial), `base_len = arenaLen packed`, and inherits `TermsPhysOK ∧ TermNamesIn`; `retire` touches only `leases` counts on the owner. |
| `Terms::rewind` (`term.rs:181-191`) | `native::verify` (`native.rs:205`), `validate_signature` (`parse.rs:3739-3745`, called at `parse.rs:1819`), `Nested::check_zero_rank` (`inductive.rs:2488-2515`, rewind at `:2513`), worker `check_one` (`parse.rs:3654, 3658, 3663`), `Input::rollback` (`parse/transaction.rs:586`) (plus `rewind_nodes` in off-path export reader `parse.rs:1053`) | Checks `drain_from`/`truncate`/`clear_all_if_above`/`hints.pop` (`scope_backend.rs:2733-2791`, `verified_level_store.rs:45-54`). | Rewind is **not** monotone for external `StorePhysOK.strIn` (see §3.2 Step 6 & §4). | `terms_rewind_phys_frame` (§1.4), over `terms_rewind_store_frame` (`L/Stateful/Phys.lean`; a truncation that cuts into a base reaches `Arc::get_mut` through `arc_exclusive_mut`, discharged by the theorem `arcGetMutLaw` about `FunsExternal.lean`'s proof-device `Arc.get_mut`), restoring `TermsPhysOK`, `TermNamesIn`, and the exact arena values of the checkpointed `t₀`. |

Notice that **every single term-store operation above already has its `StoreOK`/`LevelArenaWF`/`InstOK` preservation theorem proved on trunk `4a07cef17c`**. The only new lemmas needed at the `Terms` layer in Milestone 2 are the short `TermNamesIn` corollaries for each row above (~150–250 lines total).

A signature passes `valid_expr` only if its type has an occupied packed slot. For a natural literal the node view exposes the tag without reading the literal in `nats`. In `into_decl_denotes`, use the slot to bound the handle and apply `denotesTerm_total_of_wf` with the physical invariant. A fingerprint that decodes pooled universe arguments uses `TermStoreWF` for the bound on `level_args`; the extracted reader computes each index in `usize`.

`View::class` and `View::nonrec_structure` read the view's declaration metadata when its slice is nonempty and the environment's declarations otherwise. To transport either result across views, carry the metadata equality as well as equality of the declarations read. The instantiation cache `Store::insts` is a `Lossy<16>`. A successful lookup checks the full key and the current epoch. Growth replaces the slots, collisions can evict an entry, and clearing advances the epoch of a nonempty table. On wrap it clears each slot’s epoch bits and resumes at epoch one. Use `lossy_get_has`, `lossy_insert_spec` and `lossy_clear_empty` at their respective calls.

---

## 3. Paper proof of the pure physical `Engine` and `Checker` frame lemma

This section gives the source frames. Apply them at a generated call only through a proved equation for the same result and state, or transport the frame across a proved simulation modulo the cancellation token (§4.1). On a refusal or cancellation prove the physical postcondition on the run itself. The generated checker proofs depend on the worker induction in [plan §4](stateful-layer-plan.md#4-state-per-milestone), row 4.

### 3.1 Exact Lean statement (zero `EnvOK`, zero `StoreInv`, zero `Context` resolution semantics)

```lean
/-- Name-blind string-handle bound on `nbe::Store` (Finding F2): every `Val::Str(e)` pushed into
`s.vals` is a valid handle into `scope.packed`. -/
def StoreStrIn (s : nbe.Store) (scope : scope_backend.Storage) : Prop :=
  ∀ i slot e, s.vals.val[i]? = some slot → slot.val = .Str e → e.val < arenaLen scope.packed

/-- Name-boundedness half of `StorePhysOK` (Finding F3): every `Name` handle inside `s.u.levels`
or `s.vals`'s `Head::{Const, Proj}` is interned in `names`. -/
structure StoreNamesOK (s : nbe.Store) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ i slot, s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True
  -- (`neus` stores only indices into `vals` and `Head`s already pushed via `vals`, so `valNames`
  -- covers neutral heads; `substs.params` are only read for parameter matching in `instantiate_levels`
  -- and never written into `Univ::Param`.)

/-- Pure physical invariant of an `nbe::Store` relative to `(scope, names)`. Factors into the
name-blind handle bound `StoreStrIn` and the name bound `StoreNamesOK`. -/
structure StorePhysOK (s : nbe.Store) (scope : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  strIn : StoreStrIn s scope
  names : StoreNamesOK s names

/-- Every resolved `Option Name` inside a `nbe::Known` (`nbe.rs:1210-1225`) is below `arenaLen names`. -/
def KnownNamesIn (k : nbe.Known)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ n, k.nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_zero = some n → n.val < arenaLen names) ∧
  -- ... and likewise for the remaining `Option U32` fields of `k` (`nbe.rs:1210-1225`).

/-- Every resolved `Option Name` inside a `synthetic::Context` is interned in `names`.
(Vacuous at `Context::LIVE`, where `names = [None; 25]` and `known = Known::NONE`; at `Context::LIVE`,
`NameKeysOK` bounds `env.name_map` lookups made by `Known::new` and `synthetic::resolve`/`require`.) -/
def ContextNamesIn (ctx : synthetic.Context)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ o ∈ ctx.names.val, ∀ n, o = some n → n.val < arenaLen names) ∧
  KnownNamesIn ctx.known names

/-- Every local declaration registered on `Engine.locals` holds in-range expression handles. -/
def LocalsIn (locals : alloc.vec.Vec (U32 × Option U32))
    (scope : scope_backend.Storage) : Prop :=
  ∀ p ∈ locals.val, p.1.val < arenaLen scope.packed ∧ ∀ v, p.2 = some v → v.val < arenaLen scope.packed

/-- Every error whose `Diagnostic.storage` was attached carries well-formed, name-bounded terms. -/
def ErrorPhysOK (err : error_ast.Error error.Diagnostic)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ st, (match err with | .Invalid d | .Unsupported d => d.0.storage) = some st →
    TermsPhysOK st.terms ∧ TermNamesIn st.terms names

/-- An error no `attach` has run on. -/
def ErrorNoStorage (err : error_ast.Error error.Diagnostic) : Prop :=
  (match err with | .Invalid d | .Unsupported d => d.0.storage) = none

/-- Name-blind expression handle bound on a diagnostic expression. -/
def DiagExprSourceIn (de : nbe.diagnostic.DiagnosticExpr) (scope : scope_backend.Storage) : Prop :=
  match de with
  | .Source _ e => e.val < arenaLen scope.packed
  | _ => True

/-- Name-boundedness half of a diagnostic expression. -/
def DiagExprProjIn (de : nbe.diagnostic.DiagnosticExpr)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Name-blind half of `FailurePhysOK`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< arenaLen scope.packed`, and every carried error has no storage yet. -/
def FailureExprPhysOK (f : nbe.Failure) (scope : scope_backend.Storage) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd =>
      match pd.kind with
      | .Mismatch m => m.e.val < arenaLen scope.packed ∧ m.a.val < arenaLen scope.packed
      | .FunExpected de err | .InvalidProj de err => DiagExprSourceIn de scope ∧ ErrorNoStorage err
      | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprSourceIn de scope
      | .LetTypeMismatch binder _ _ => binder.val < arenaLen scope.packed
      | .ExprTypeMismatch _ _ => True

/-- Name-bounded half of `FailurePhysOK`: every `Projection` name inside `pd` is interned in `names`. -/
def FailureNamesOK (f : nbe.Failure)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic pd =>
      match pd.kind with
      | .FunExpected de _ | .InvalidProj de _ | .TypeExpected de | .AppTypeMismatch de _ _ =>
          DiagExprProjIn de names
      | _ => True

/-- Name-blind physical invariant of an `nbe::Engine` (`nbe.rs:1312-1368`). Takes NO premise on
`TermNamesIn`, `EnvNamesIn`, `EnvOK`, `StoreInv`, `CachedContextOK`, or `World`. -/
structure EngineTermsPhysOK (en : nbe.Engine) : Prop where
  terms       : TermsPhysOK en.t
  storeStr    : StoreStrIn en.s en.t.scope
  locals      : LocalsIn en.locals en.t.scope
  frozen      : en.packed.val <+: arenaVals en.t.scope.packed ∧
                en.extra.val <+: arenaVals en.t.scope.extra
  failureExpr : ∀ f, en.failure = some f → FailureExprPhysOK f en.t.scope

/-- Name-boundedness companion to `EngineTermsPhysOK` over row table `rows`. Works uniformly at
both captured contexts and `Context::LIVE`, and on both live inputs and cached worker snapshots. -/
structure EngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames       : TermNamesIn en.t en.env.names
  storeNames   : StoreNamesOK en.s en.env.names
  envRows      : EnvRows en.env rows                         -- Check/EnvInvariant.lean:65
  envNames     : EnvNamesIn rows (arenaLen en.env.names)
  keys         : NameKeysOK en.env                           -- Session/Core.lean:21 (bounds `name_map` at LIVE)
  known        : KnownNamesIn en.known en.env.names          -- set by `Known::new` in `Engine::new` (`nbe.rs:1913`)
  ctxNames     : ContextNamesIn en.context en.env.names
  params       : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full pure physical invariant of an `nbe::Engine`: the name-blind half `EngineTermsPhysOK`
paired with the name-bounded companion `EngineNamesOK`. -/
structure EnginePhysOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  terms : EngineTermsPhysOK en
  names : EngineNamesOK rows en
```

**Why `EngineTermsPhysOK` and `EngineNamesOK` are kept separate (do not merge them):** inside `Nested::check_zero_rank_inner` (`inductive.rs:2519-2565`) and its helper `zero_rank_nested_family` (`inductive.rs:2592-2663`), `Nested::new_template` mints synthetic auxiliary name ids counted down from `u32::MAX` (`fresh_local_name`, `inductive.rs:2432-2442`) and `tmpl.replace_ctors` stores `Node::Const` nodes with those out-of-table ids in `input.t`. Between the first `replace_ctors` and the single `input.t.rewind(t_cp)` after the group loop (`:2513`), global `TermNamesIn` — and therefore `EngineNamesOK` — is false, while `tmpl.bind` (`:2867-2881`) and subsequent groups' `Nested::new_template` (`:2637`, calling `param_locals` which runs `Checker`) still execute. None of the structural term-store invariants (`TermsPhysOK`, `StoreStrIn`, `LocalsIn`, `frozen`, `FailureExprPhysOK`) depends on `env.names`: the builders take no `Environment`, and any panic on an out-of-table name lookup (`env.names()[n]`) produces `Result.fail` in Aeneas, where `= ok` is vacuous. So `check_zero_rank_inner` runs entirely under the name-blind half `EngineTermsPhysOK`, and `input.t.rewind(t_cp)` restores exact `arenaVals` of `t₀` and recovers global `TermNamesIn` in one line on both `Ok` and `Err`.

**Main theorems (`engine_terms_phys_frame` and `engine_phys_frame`, stated for every `Engine` constructor/entry point and every outcome `r`):**

```lean
/-- Constructors `Engine::new` (`nbe.rs:1884`) and `Engine::without_native` (`:1959`) establish
`EngineTermsPhysOK en` (with `en.failure = none`) from `TermsPhysOK`, `StoreStrIn` (trivial for
`Store::default()`), and frozen prefix (`packed`, `extra`); adding `TermNamesIn`, `StoreNamesOK`,
`EnvRows`, `EnvNamesIn`, `NameKeysOK`, `ContextNamesIn`, and `params` in range establishes
`EngineNamesOK rows en` (`Known::new` at `nbe.rs:1913` gives `KnownNamesIn en.known` from
`ContextNamesIn` when dead and from `NameKeysOK.tables` on `env.name_map` when `Context::LIVE`). -/

/-- `push_local` / `initialize_locals` (`nbe.rs:1992-2003`) preserve `EngineTermsPhysOK` (and
`EngineNamesOK rows`, with `t` unchanged) when the pushed `(ty, value)` handles satisfy
`< arenaLen en.t.scope.packed`; `into_parts` (`:2005`) projects out `TermsPhysOK en.t ∧ StoreStrIn`
(and `TermNamesIn en.t en.env.names ∧ StoreNamesOK` when `EngineNamesOK` holds). -/

/-- Name-blind half: for every `op` among `check_decl_type` (`:6655`), `check_decl_value` (`:6739`),
`eval_term` (`:6808`), `infer_term` (`:6814`),
`level_of_sort` (`:6834`), `is_sort_zero` (`:6840`), `weak_head` (`:6847`), `types_agree` (`:6853`),
`read_back` (`:6859`), and for EVERY panic-free outcome `r` (`Ok _` OR `Err err`): -/
theorem engine_terms_phys_frame {en en' : nbe.Engine}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    (h : op en args = ok (r, en')) (hok : EngineTermsPhysOK en) (hargs : ArgsIn en args) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → OutHandleIn en' e)

/-- Full frame (adding the name-bounded companion for normal callers: `query`, `declare`, worker
`check_one` / `err.import`, `native::authorized`): -/
theorem engine_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    (h : op en args = ok (r, en')) (hok : EnginePhysOK rows en) (hargs : ArgsIn en args) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → OutHandleIn en' e) ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names)
```
where `ArgsIn en args` says only that any `Expr` argument (`ty`, `value`, `e`) has `e.val < arenaLen en.t.scope.packed` (and for `push_local`/`initialize_locals`, every pushed local's `ty` and optional `value` is `< arenaLen en.t.scope.packed`; nothing about `V` handles, `EnvOK`, or `StoreInv`), and `OutHandleIn` says that `read_back` returning `Ok e` gives `e.val < arenaLen en'.t.scope.packed` and `export_level` returning `l` gives `l.val < arenaLen en'.t.u.levels`.

**Corollaries for `Checker` (`checker_terms_phys_frame` and `checker_phys_frame`):** for every method of `check::Checker` (`new`, `with_safety`, `continuing`, `local`, `bind`, `telescope`, `infer_sort`, `ensure_sort`, `pi`, `is_prop`, `infer`, `whnf`, `reduce`, `certify`, `defeq`, `named_const`, `into_parts`) and every outcome (`Ok` or `Err`), `EngineTermsPhysOK ck.en` is preserved together with `TermsPrefix ck.en.t ck'.en.t` and `OutHandleIn` on `Ok` (with zero `TermNamesIn` premise; `Checker::bind` in particular uses only `abstract_range`/`abstract_free`/`Terms::node`), and when `EngineNamesOK rows ck.en` holds at entry, `EngineNamesOK rows ck'.en` and `ErrorPhysOK` on `Err` are preserved as well.

**Closure of raw names.** [M3 §2.9](stateful-layer-m3-inductive.md) asks whether each name an evaluation can introduce satisfies a predicate `P`. An in-range name can still lie outside that set. On the non-live run supply `EngineTermsPhysOK` (including agreement of the cached `packed` and `extra` prefixes with the term store, `StoreTermsIn` and `LocalsIn`), `EnvRows`, `EnvHandlesIn` and bounds on the input expressions. Without prefix agreement a cached constant can replace a sort at the same handle. Without bounds an unreadable handle can acquire a mention as the arena grows. Neither the transfer premises nor a token comparison excludes these cases.

Supply `TermNamesPred` on expression inputs, `StoreNamesPred` on the actual store and `EngineNamesPred` for the reachable row edges, locals and resolutions. At captured initialization `context.known` supplies `en.known`. Check the eleven slots that can introduce heads and the corresponding fallback positions in `context.names` (`KnownIntroSlots`, `introSpellingIndices`). Carry this closure through cache hits and store changes on either verdict. On success export closure of each expression returned, including the reduced node, domain and body `(w, a, b)` of `Checker.pi` (`check.rs:367-371`). The caller uses `w` as a binder, checks a local from `a` and substitutes into `b` (`inductive.rs:1697-1712`). At a block stage use `BlockStageInv`, or `BlockStageInvDuringSave` inside the save. Their `context` fields give the non-live condition via `ContextWellFormed.of_cached`, `phys` supplies the rows and handle bounds, and `store` supplies the stored term bounds. Derive the transfer facts from the during-save fields directly while the declaration map is saved. The run proofs, the bounds on new inputs and locals, and closure of the contributing row edges and resolutions remain open. Keep the global name bound of `EnginePhysOK` out of this generic argument so the separate term frame still applies during zero-rank checking.

### 3.2 Proof structure (six sequential steps, down to named lemmas)

In Steps 1–5 below, every lemma factors cleanly into its name-blind half (preserving `EngineTermsPhysOK` and `TermsPrefix` with zero `TermNamesIn`/`EnvNamesIn`/`StoreNamesOK` premises) and its `EngineNamesOK` companion (preserving `TermNamesIn`, `StoreNamesOK`, `FailureNamesOK`, and `ErrorPhysOK` whenever `EngineNamesOK` holds at entry).

#### Step 1 — Core evaluator (`Proof.Core.functions`): `t` unchanged, `StoreStrIn`/`StoreNamesOK` & `FailureExprPhysOK`/`FailureNamesOK` preserved
- **`evaluator_keeps_terms`** (`Layered/Nbe/Physical/EngineTermsFrame.lean:672`, *already proved on trunk `4a07cef17c`*): for every function in `Proof.Core.functions`, `out.t = en.t` unconditionally on both `Ok` and `Err` (exposing one 3-line public projection via `terms_from_core` per core function used, as in `:692-703`). Hence `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`, `LocalsIn`, and `frozen` are preserved trivially with zero premises.
- **`storePhysOK_of_default`, `storePhysOK_of_resets`, `knownNamesIn_of_new`:** `Store::default()` has `vals = [Unused]` and `u.levels = [Zero]`, so `StoreStrIn` and `StoreNamesOK` hold trivially; `clear` (`nbe.rs:692`), `release_values` (`:818`), `reset_keeping_verdicts`, `with_verdicts`, and `for_context` (`:878-885`) either keep `vals`/`u.levels` or reset them to default, preserving both. `Known::new(env, context)` (`nbe.rs:1234, 1913`, `synthetic.rs:99-114`) yields `KnownNamesIn` from `ContextNamesIn` when `context.live = false` and from `NameKeysOK.tables` (`nameGet ev q = ok (some n) → arenaCell ev.names n.val = some q`, `Check/InternName.lean:91`) when `Context::LIVE`.
- **`evaluator_storePhysOK`:** by `Proof.Core.induct` (same mutual fixpoint induction as `EngineTermsFrame.lean:673`, now with `Err(Fail)` populating `en.failure` via `fail`/`fail_str`/`fail_depth_limit`/`fail_lookup` at `nbe.rs:2026-2059` and `diagnostic::{replace_invalid_proj, binder_failure, source_binder}` at `nbe/diagnostic.rs:104-137`), every `Proof.Core` step preserves `StoreStrIn` + `FailureExprPhysOK` (name-blind half), and when `EngineNamesOK` holds, also preserves `StoreNamesOK` + `FailureNamesOK`:
  - `Val::Str(e)` is pushed only at `nbe.rs:3380` when evaluating `Node::Str(_)` at `e`, where `e` was just indexed via `en.view().view_node(e)`, so `e.val < arenaLen en.t.scope.packed`.
  - `s.u.levels` is written only by `import_level` (`nbe.rs:3075`, copying `Univ::Param(p)` from `en.t.u.levels`, in range by `TermNamesIn.levels`) and by `s.u.succ`/`max`/`imax`/`subst_level` (which copy `Univ::Param` from `s.u.levels`, in range by `StoreNamesOK.lvlNames`).
  - `Head::Const(n, ..)` is pushed only via `en.constant(n, ..)` (`nbe.rs:2233`), where `n` comes from `Node::Const(n, _)` in `en.t.scope` (`TermNamesIn.nodes`), a row returned by `en.view().decl(m)` (`EnvRows.{map, dense}` + `EnvNamesIn`), `en.known` (`KnownNamesIn`), or `synthetic::require` → `en.view().decl(n)` (`NameKeysOK` / `ContextNamesIn` + `EnvRows.names` + `EnvNamesIn`).
  - `Head::Proj(n, ..)` is pushed only via `en.neutral_proj`, where `n` comes from `Node::Proj(n, ..)` in `en.t.scope` (`TermNamesIn.nodes`) or an existing `Head::Proj` (`StoreNamesOK.valNames`).
  - `Failure::Diagnostic` payloads (`DiagnosticExpr::Source(_, e)`, `DiagnosticExpr::Projection(_, n, _)`, `Mismatch`, `LetTypeMismatch`) store only `Expr` handles read from `en.t.scope` / input args (giving `FailureExprPhysOK`) and `Name` handles read from `Node::Proj` in `en.t.scope` (giving `FailureNamesOK` under `TermNamesIn.nodes`).
  - Every error the core constructs has no storage: storage is set only by `Diagnostic::attach` (`error.rs:291`), which is called at `nbe/diagnostic.rs:363`, at `check.rs:59` and inside `error.rs` (`:314, 320, 348`), never by a function of `Proof.Core`. So a `Failure::Error` payload and the error a `FunExpected` or `InvalidProj` kind carries satisfy `ErrorNoStorage`.

#### Step 2 — `Engine::export_level` (`nbe.rs:3096-3105`)
- **`export_level_phys_frame`** (extends `export_level_frame`, `Layered/Check/Checker.lean:65`): by `partial_induct nbe.Engine.export_level`:
  - Each case reads `u = self.s.u.levels[l]`:
    - `Zero`: calls `terms_level_phys_frame` with `UnivNamesIn _ .Zero = True`.
    - `Param p`: `terms_level_phys_frame` preserves `TermsPhysOK` and `TermsPrefix` and returns `l' < arenaLen out.t.u.levels` (name-blind half); under `StoreNamesOK.lvlNames`, `p.val < arenaLen self.env.names` gives `TermNamesIn`.
    - `Succ a`, `Max a b`, `IMax a b`: recursive calls preserve `EngineTermsPhysOK` (and `EngineNamesOK`) and `TermsPrefix` (note: `StoreStrIn`, `StoreNamesOK`, `LocalsIn`, and `frozen` are monotone under `TermsPrefix` because `en.t.scope` is untouched and `en.t.u.levels` only grows!); then `terms_level_phys_frame` interns the compound level.

#### Step 3 — `Engine::quote` and `Engine::quote_body` (`nbe.rs:6582-6650`)
- **`quote_phys_frame`** (by `partial_induct` on the `Proof.Quote` mutual block `{quote, quote.closure, quote_body, quote_loop}`):
  - `Val::Unused`: returns `Err(Fail)` with `en.failure = some (.Error _)` (`ErrorNoStorage`).
  - `Val::Sort(l)`: `export_level_phys_frame` + `terms_node_phys_frame` (`NodeNamesIn _ (.Sort _) = True`).
  - `Val::Nat(i)`: `terms_node_phys_frame` (`NodeNamesIn _ (.Nat _) = True`).
  - `Val::Str(e)`: returns `Ok e` with `en` unchanged; **`StoreStrIn` gives `e.val < arenaLen en.t.scope.packed`** (Finding F2!).
  - `Val::Lam` / `Pi` / `LamType`: `lam_domain` (`Proof.Core`, Step 1: `t` unchanged, `StoreStrIn`/`StoreNamesOK` kept) → `quote(dom)` (IH) → `fresh` (`Proof.Core`, Step 1) → `quote_body` (calls `apply`/`instantiate` in `Proof.Core` + `quote`, IH) → on `Err(Fail)`, `binder_failure` only pushes to `PendingDiagnostic.binders` inside `en.failure` (never mutates `t`, preserves `failureExpr`/`failureNames`); on `Ok`, `terms_node_phys_frame` for `Lam`/`Pi` (no new names).
  - `Val::Neutral(h, sp)`:
    - `Head::Var`: `terms_node_phys_frame` for `Bound`.
    - `Head::Local`: `terms_node_phys_frame` for `Free`.
    - `Head::Proj(n, i, s)`: IH on `s` + `terms_node_phys_frame` for `Proj(n, i, se)` (name-blind for `TermsPhysOK`; **`StoreNamesOK.valNames`** gives `n.val < arenaLen en.env.names` for `TermNamesIn`, Finding F3!).
    - `Head::Const(n, l, _)`: loop of `export_level_phys_frame` + `terms_constant_phys_frame` (name-blind for `TermsPhysOK`; **`StoreNamesOK.valNames`** gives `n.val < arenaLen en.env.names` for `TermNamesIn`, Finding F3!).
    - Spine loop (`nbe.rs:6632-6638`): each iteration runs IH on `a` (preserving `EngineTermsPhysOK` / `EngineNamesOK` and returning `a' < arenaLen t.scope.packed`) then `terms_app_phys_frame` (no new names).
  - Concludes: on **both** `Ok e` and `Err(Fail)`, `EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t` (plus `EngineNamesOK rows en'` when `EngineNamesOK` held at entry); on `Ok e`, `e.val < arenaLen en'.t.scope.packed`; on `Err(Fail)`, `en'.failure = some f` with `FailureExprPhysOK f en'.t.scope` (and `FailureNamesOK f en'.env.names` under `EngineNamesOK`).

#### Step 4 — `nbe::diagnostic` (`nbe/diagnostic.rs:143-367`)
- **`diagnostic_expr_phys_frame`** (`nbe/diagnostic.rs:143-179`, assuming `EngineTermsPhysOK en` — and optionally `EngineNamesOK rows en` — and `e.val < arenaLen en.t.scope.packed`):
  1. `exact_vars(e)` (`:145`): reads `en.t`, mutates only `en.s.exact_vars`, leaves `en.t`, `s.vals`, `s.u.levels` unchanged.
  2. Loop (`:152-163`): each iteration calls either `quote(value)` (Step 3: preserves `EngineTermsPhysOK` / `EngineNamesOK` and `TermsPrefix`, returns `term < arenaLen t.scope.packed`) or `t.node(Sort 0)` (`terms_node_phys_frame`, returns `< arenaLen t.scope.packed`). Thus every `v ∈ values` satisfies `v.val < arenaLen t.scope.packed`!
  3. Optional universe substitution (`:165-177`): exports each level via `export_level_phys_frame` (each resulting `l < arenaLen t.u.levels`), then calls `terms_instantiate_levels_phys_frame` (Step 2 + §2: preserves `TermsPhysOK`, `TermsPrefix`, and under `EngineNamesOK` also `TermNamesIn`, returning `e' < arenaLen t.scope.packed`).
  4. `engine.t.subst_many(e', &values)` (`:178`): all elements of `values` are `< arenaLen t.scope.packed`, so `terms_subst_many_phys_frame` (§2) preserves `StoreOK` (including `ValuesOK` and `BlockOK`!), `LevelArenaWF`, `InstOK`, `TermsPrefix`, and under `EngineNamesOK` also `TermNamesIn`.
- **`diagnostic_term_phys_frame`** (`:181-195`): dispatches to `quote_phys_frame`, `diagnostic_expr_phys_frame`, `terms_app_phys_frame`, and `terms_node_phys_frame` (on `Projection(_, name, _)`, `FailureNamesOK` gives `name.val < arenaLen en.env.names` for the `EngineNamesOK` half).
- **`build_diagnostic_phys_frame`** (`:197-295`): every arm calls only `quote_phys_frame`, `diagnostic_term_phys_frame`, `diagnostic_expr_phys_frame`, `ty_value` (Step 1), and `NodeView::App` projection (`:207`, reading `en.view().view_node(prefix)` — children of an in-range node are in range by `StoreOK.terms.decodes`).
- **`exception_phys_frame`** (`:298-347`): by `partial_induct` on the outer `loop`:
  - `Failure::Error`: returns immediately (`en` unchanged).
  - `Failure::Diagnostic`: `restore_diagnostic_state` (`:83, 305, 308, 341`) writes only `d`, `depth`, `eager`, `probe`, `aborted` (never `t`, `s`, `env`, `locals`); `build_diagnostic_phys_frame` + inner `pending.binders` loop calling `quote_phys_frame` on each `domain` preserves `EngineTermsPhysOK` (and `EngineNamesOK`) ∧ `TermsPrefix` on every iteration and exit (taking `engine.take_failure()` on `Err(Fail)` at `:344`).
- **`error_attach_phys_ok`** (`error.rs:240-298, 347`): `Diagnostic::attach` takes `&Terms` immutably, so `engine.t` is untouched in the name-blind half. For the `EngineNamesOK` half (`ErrorPhysOK`), `Diagnostic::attach` returns at once when the error already has storage (`error.rs:241-243`), so the lemma takes `ErrorNoStorage err` (supplied by `exception`: a `Failure::Error` payload by `FailureExprPhysOK`, a fresh `Error::structured`/`Error::with_presentation` from `build_diagnostic`, or `replace_exception` which clears storage at `error.rs:353-357`), and runs `Importer` from `engine.t` into a fresh `Terms::new()` (`terms_new_phys_ok`), calling `target.u.level` (`error.rs:486`), `target.constant` (`:523`), and `target.node` (`:534`). Given `TermsPhysOK terms ∧ TermNamesIn terms env.names`, post-order traversal guarantees every imported child is in range, establishing `ErrorPhysOK err env.names` (`TermsPhysOK st.terms ∧ TermNamesIn st.terms env.names`).
- **`verdict_phys_frame`** (`:349-367`):
  - `Ok value` → `en` unchanged.
  - `Err(Fail)` with `engine.wanted().is_some()` (`:356`) → `en.failure` cleared (`take_failure`), `en.t` unchanged (`storage = none`, so `ErrorPhysOK` holds vacuously).
  - Otherwise → `exception_phys_frame` followed by `error_attach_phys_ok` (`:363`).
  - Concludes `EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t` (and `EngineNamesOK rows en' ∧ ErrorPhysOK err en'.env.names` when `EngineNamesOK` held at entry) on **every** outcome.

#### Step 5 — Top-level `Engine`, `Checker`, and `Error::import` corollaries
- **`engine_terms_phys_frame` and `engine_phys_frame`.** For the result-valued wrappers above, compose Step 1 (Step 3 for `read_back`) with Step 4 (`verdict_phys_frame`). When `is_sort_zero` gets a sort after a successful verdict, apply the level comparison frame as well. The Boolean `is_level_zero` needs only the level comparison frame. Equal operands and cache hits leave the engine unchanged. A cache miss writes only `s.level_eqs` (`nbe.rs:5898-5909`), preserving both physical invariants and the terms.
- **`checker_terms_phys_frame` and `checker_phys_frame`:** every `Checker` method composes `engine_terms_phys_frame` / `engine_phys_frame`, `export_level_phys_frame` (`infer_sort`, `check.rs:341`), and the §2 lemmas for `local` (`t.node(Free)`, updating `LocalsIn`), `bind` (`abstract_range`, `abstract_free`, `t.node(Lam/Pi)`, name-blind), `telescope` (`subst_many` with `values` all `< arenaLen packed`), and `named_const` (`synthetic::require` → `env.get(n)?` gives `n.val < arenaLen env.names` by `EnvRows.{map, dense, names}` + `EnvNamesIn`, then `terms_constant_phys_frame`).
- **`error_import_phys_frame`** (`error.rs:366-386`, called at `parse.rs:2592` on a failing batch): `Importer::level` (`error.rs:461-490`) calls `target.u.level(node)` (`:486`), and `Importer::expr` (`:491-535`) calls `target.constant(n, &us)` on `Node::Const` (`:523`) and `target.node(node)` on all other nodes (`:534`). Given `ErrorPhysOK err s.env.names` (guaranteed for every worker-returned error by `engine_phys_frame` / `error_attach_phys_ok` — see §4), post-order traversal feeds in-range handles to `terms_level_phys_frame`, `terms_constant_phys_frame`, and `terms_node_phys_frame`, preserving `TermsPhysOK s.t ∧ TermNamesIn s.t s.env.names ∧ TermsPrefix`.

#### Step 6 — `native::authorized` and `verify` (`native.rs:134-207`) and `StorePhysOK.strIn` across every rewind
- **The verifier's frame (`native_verify_frameP`, `L/Check/NativeVerdicts.lean`):** the proof uses `native_verify_indP` for the recursive authorizations and `verifier_op_step_frameP` for the operation and rewind. It takes returning runs of the generated bodies on legal replies because the verifier's engine reads the cancellation flag and capacities ([session-refinement.md](session-refinement.md), "Native verdict maps", statements (a) to (c)). From `StoreOK`, `LevelArenaWF`, `InstOK t`, `EnvOK t ev ctx rows`, the known record with `KnownResolutions`, `DeclsClosed t ev` and `VerdictsOK t ev ctx vs`, a run of `native.verify` with either verdict gives
  ```lean
  structure NativeRecordPost (t out : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
      (rows : U32 → Option env.Decl) (after : NativeVerdicts) : Prop where
    store : StoreOK out.u.levels out.scope
    levels : LevelArenaWF out.u.levels
    inst : InstOK out
    env : EnvOK out ev ctx rows
    closed : DeclsClosed out ev
    nodes : termCell out.scope = termCell t.scope
    levelCells : arenaCell out.u.levels = arenaCell t.u.levels
    arenas : TermArenasEq out.scope t.scope
    packing : PackingKeep t out
    bounds : out.scope.free_bounds = t.scope.free_bounds
    verdicts : VerdictsOK out ev ctx after
  ```
  **exact equality of the cells** of the six term arenas and of `u.levels` (stronger than `TermsPrefix`), the free-bound arena unchanged, and each base's flat backing kept. `authorized_verdictsP` gives the same post for a run of `native.authorized` with the receipt of a positive answer, and `record_frame_verdictsP` for a run of `native.record`. The callers apply them where they hold these premises: a query after its flush, a worker on its dispatch snapshot, `take_package_store` at the start of an inductive block (`inductive.rs:769`) and `freeze` on a quiescent input. The recording frame gives `take_package_store_frameP` and `check_block_recorded_holderP` for the block, and the following physical corollary for the recording pass (`L/Stateful/Module.lean`):
  ```lean
  theorem native_record_phys_frameP
      (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
      (henv : EnvOK t ev ctx rows) (hknown : nbe.Known.new ev ctx = .ok ctx.known)
      (hres : KnownResolutions ev ctx ctx.known) (hclosed : DeclsClosed t ev)
      (hhold : HolderOK t ev ctx.known vs)
      (legal : AllReplies (LegalReply pureClosures owner) q)
      (run : let body := Twin.Body.Kernel.native.record t ev ctx vs ops
        body.eval body.entry q = .ok ((t', vs'), rest)) :
      TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsCellsEq t' t ∧ HolderOK t' ev ctx.known vs' ∧
      TermArenasEq t'.scope t.scope ∧ PackingKeep t t' ∧ t'.scope.free_bounds = t.scope.free_bounds
  ```
  `TermNamesIn t' ev.names` follows from `TermNamesIn t ev.names` because the cells are restored identically.
  - **Backing across a recording pass.** `NativeRecordPost.packing` gives exact equality of the flat bases of the seven storage arenas and the level arena. Its level-map clause takes `ArcGetMutLaw`. The post also preserves the whole free-bound arena. `Layered.Stateful.TermsBackingKept` covers lease counts, whether the bases are flat, the packed hint index, the storage base length and preservation of unpacked hint bases. Neither relation identifies a fork or a private base. For `freeze`, `native_record_backingP` in `L/Stateful/Module.lean` splits each authorization with `nativeAuthorized_callsP` (`L/Check/VerifierCalls.lean`). A hit leaves the terms, map and cursor unchanged. On a miss the proof composes the incoming frame with the first projection of `native_verify_backingP` on the actual `verify` subrun. The authorization inserts the verdict into the map returned by that subrun. The statement takes zero leases on the two mutable hint maps. The proof preserves their incoming counts without using that premise.
  - **Backing across a retry.** In `L/Stateful/NativeBackingP.lean`, `native_verify_backingP` and `native_authorized_backingP` apply `native_verify_indP` and `native_authorized_indP` with precondition `True`. Given the legal cursor and a returning run of the generated body, each proves `Layered.Stateful.TermsBackingKept t t'` and `Layered.Session.MapKeep t t'` for either Boolean result, including a negative verdict after a cancelled schema check. Neither proof requires zero leases, well-formedness or unpacked storage. For worker and query retries in row 4, apply `native_authorized_backingP` to the terms `t` and verdict map returned by `into_parts` (`check.rs:47-50`, `parse/query.rs:92-95`). Use the same run as `authorized_verdictsP`, with the same legal cursor, returned terms `t'`, verdict map and suffix. `MapKeep` gives `t'.u.map.base.flat = t.u.map.base.flat` exactly, so `LevelMapBaseOK.of_mapKeep` transports the read premise. Use the preserved packed hints and the restored term cells to transport `HintIndexOK`. Compose both relations across attempts for `CheckJobPost` and `QueryLoopPost` in `L/Stateful/FlushP.lean`.
  - **The parts of a run of `verify`** (`native.rs:165-207`):
    1. Recursive dependency calls (`:182-193`) are runs of `authorized`, each on the cursor the previous one left; their posts compose (`NativeRecordPost.trans`).
    2. `Known::new(env, context)` (`:194`) and `boolean(env, &known)` (`:202`) return names `< arenaLen ev.names` by `knownNamesIn_of_new` + `EnvRows` + `EnvNamesIn`; `Closure::of` (`:177`) returns keys of `env.decls` (`EnvNamesIn`).
    3. `Engine::without_native` (`:199`, `nbe.rs:1959`) starts with `Store::default()`; its run gives the engine invariant at the native-free world (`verifier_engine_invP`).
    4. `verifier.en.t.succ(0)` (`:201`) and every `Verifier` builder (`native.rs:450-509, 1996`: `node` of `Free`/`Nat`/`Sort`/`Pi`/`Lam`, `constant`, `apps`, `abstract_free`) + every schema `Engine` check only append to the term store, on **both** `Some` and `None` outcomes, via §2 + Step 5 (`engine_phys_frame`).
    5. `t.rewind(checkpoint)` (`:205`) restores the cells: `verifier_rewind_frame` (`L/Check/VerifierRewind.lean`) from the store invariants at the entry and `TermsPrivExt` from the entry to the built terms, with `ArcBaseGetMutLaw` a theorem about `FunsExternal.lean`'s proof-device `Arc.get_mut`; `terms_rewind_store_frame` (`L/Stateful/Phys.lean`) is the physical form.
- **Why `StorePhysOK.strIn` survives every `Terms::rewind` in the kernel** (even though `strIn` is not monotone under arena truncation):
  1. `native::verify` (`native.rs:198-205`): `checkpoint = t.checkpoint()` is taken *after* the caller's store was filled (and `verify`'s private `Engine::without_native` store is dropped at `:204`), so rewinding restores `arenaLen t'.scope.packed = arenaLen t.scope.packed` — no handle held by the caller's store is removed.
  2. `validate_signature_rep_frame` applies to either returned verdict. It takes the terms checkpoint before `builtins::validate`, uses the growth and backing frames of that call, and rewinds. It gives `ArenasExtend` in both directions and recovers `Rep` at the original model state. Arena lengths alone leave the flat backing, lease counts, packed hints and storage base length unconstrained. The zero-rank rewind uses `TermsMetaKept` for these fields. At the `instantiate_levels` and `subst_many` steps of diagnostic readback, establish that each call preserves `scope.base_len`. Supply this equality to `PrivGrow.of_growth` along with `TermArenaGrowth` and the store invariants.
  3. `Nested::check_zero_rank` (`inductive.rs:2488-2515`): `t_cp = input.t.checkpoint()` is taken at `:2511`; `check_zero_rank_inner` (`:2519-2565`) dispatches nested families to `zero_rank_nested_family` (`:2592-2663`), does not take the block's package store (`&self, input`), and creates only a local `tmpl_checks = Store::default()` (`inductive.rs:2636-2637`, passed to `Nested::new_template`, then `replace_ctors`, `copy_levels`, `bind`), which is dropped when `zero_rank_nested_family` / `check_zero_rank_inner` returns before `input.t.rewind(t_cp)` at `:2513` restores the exact pre-call `arenaLen` (and `TermNamesIn`) on both `Ok` and `Err`. Because `Nested::new_template` mints synthetic out-of-table template ids (`fresh_local_name`, `:2432-2442`), the body of `check_zero_rank_inner` runs under the name-blind half `EngineTermsPhysOK` (`checker_terms_phys_frame` on a default store), and no store that outlives the call can hold a handle above `t_cp`.
  4. Worker `check_one` (`parse.rs:3571-3605`): dispatches on `StoreAction` from `CheckingBudget::decide`: `StoreAction::Release` (`:3589-3592`) calls `store.release_values()` before `t.rewind(base)`, `StoreAction::Clear` (`:3593-3596`) calls `store.clear()` before `t.rewind(base)`, and `StoreAction::Keep` (`:3597-3602`) checks `if t.checkpoint() != base { store.clear(); t.rewind(base); }`; on `Err` (`:3584-3587`) it returns `Store::default()`. Every `t.rewind(base)` runs after resetting `s.vals = [Unused]` (vacuously `StorePhysOK.strIn`).
  5. `Input::rollback` (`parse/transaction.rs:579-586`): calls `clear_checking_stores()` (`:582`, emptying `self.stores` and resetting `self.package_verdicts`) *before* `self.t.freeze(); self.t.rewind(checkpoint.terms)` (`:585-586`).
  6. *(Off leap's typed path)* `Input::read_inner` (`parse.rs:1046`): `self.t.rewind_nodes(cp.storage)` runs only on the one-shot export reader, with no checking store live.
- **Immediate Milestone 3 payoffs:**
  1. *Query refusal after a successful flush* (`parse/query.rs:54-99`). Only the first attempt starts with `Store::with_verdicts`. For each attempt, prove the frame of the generated `answer` run on both verdicts, including opening, substitution and binding. Recover the terms and store at `into_parts` before splitting on `wanted`. A retry needs the post of the intervening `authorized` run and its separate backing proof. At a final refusal, `QueryLoopPost` preserves readiness at the flushed model without rewinding (§4).
  2. *Poisoning a refused declaration.* Recover the terms and store at `into_parts` using the checker frame on refusal. For an inductive block, compose the recorded prefix (`record_frame_verdictsP`, Step 6), the continuation’s run frame and the package return. The stages must also transport the forward rows, marks and caches for `IndFailCore`, including through a metadata replacement followed by a validation refusal ([M3 §1.6](stateful-layer-m3-inductive.md)). The quotient arm owes its own run frame. Term growth alone cannot establish `RepFailed` for either arm.

---

## 4. Worker forks (`Terms::fork_leased` and `base_len > 0`)

The source frame of §3 allows a worker's fork (`base_len > 0`). Applying it to a generated execution requires the run argument below.
- In `Terms::fork_leased` (`term.rs:144-155`) and `Storage::fork_leased` (`scope_backend.rs:2654-2695`), the fork shares the frozen base of all seven storage arenas (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`), `hints`, and `u.{levels, map}`, clears `free_tail` (`free_tail_base = usize::MAX`), `subst_cache`/`abstract_cache`/`block_cache`/`values`/`instantiated`/`instance_params`/`instance_levels`, forks `free_names`, and sets `base_len := self.packed.len()`.
- None of `StoreOK`, `LevelArenaWF`, `InstOK`, `TermNamesIn`, or any §2 frame lemma depends on `base_len = 0`: `Storage::node` uses `base_len` only to choose `include_base` in `find_hinted`, and every hint hit is still validated by `matches_hint` (`Storage::same_packed`, `scope_backend.rs:1524`). Likewise, `EnginePhysOK.frozen` (`en.packed <+: arenaVals en.t.scope.packed ∧ en.extra <+: arenaVals en.t.scope.extra`) holds immediately on a worker's `Engine::new` because `Terms::freeze` precedes `fork_leased` (`parse.rs:2750, 2828`).
- **Exact role of worker forks in Milestone 4:**
  - On an **accepted** batch, every worker's private `Terms` fork is dropped before `t.retire(lease)` (`parse.rs:2558, 2836, 2893`), so `Input.t` is untouched (only frozen and unleased).
  - On a worker error, `check_declaration` runs `declaration_error` and `attach` on the final error (`check.rs:55-63`). Establish `ErrorPhysOK` for the diagnostic actually returned, including errors already carrying storage. A failed `check_one` drops the store and adds the declaration name. When settlement imports the selected error, `settleMapError_frameP` uses its storage frame on the receiver. An attempt discarded for a native retry supplies no worker diagnostic.

**From a returned range to a checked job.** In `L/Stateful/FlushP.lean`, `check_one_phys_frameP` gives `CheckOnePost.checked` on success, including the actual successful run in `JobCheckedOKP`. Carry that witness through `check_positions_phys_soundP` and the worker or cold recheck to settlement. For each covered position, `check_job_sound_of_checkedOKP` applies `check_job_soundP`, which splits off `Store::for_context` and passes the selected store and remaining legal cursor to `check_declaration_soundP`. The deferred index identifies the entry and its strict predecessor cut for `Model.Checks`. The checks at all covered indices supply `FlushOK` via `covered_jobs_flushOK`.

**The worker's rewind.** On either verdict, `check_job_phys_frameP` supplies `CheckJobPost.backing` (`Layered.Stateful.TermsBackingKept`, `Session/Transactions.lean`) and `CheckJobPost.mapKeep`. The former supplies the base length bound for `t.rewind(base)`. The latter preserves the universe map's flat base for `checkedChildLevelMapBase`. In `check_one_phys_frameP` these fields help recover `TermsForkEq` after a successful job. On error the worker returns a fresh default store. The child terms and the decorated error retain the physical and string guarantees from `CheckJobPost`.

**Returning stores to the pool.** A successful wait supplies the outcome of the submitted work. Use `settle_worker_outcomeP` on the received outcome and handle disconnection and refusal separately. The key of a returned store is read off the run: `check_job_verdict_knownP` gives `store.verdict_known = job.context.known`, because `Store::for_context` selects a store with the job context's key, `check_declaration` asserts that this context is not live (`check.rs:28`), and a check under such a context keeps the store's key. `worker_store_at_base` takes that key and the store's generation tag and returns the store's interpretation over the parent: a retained store is transported when the worker's node arenas equal the parent's raw values (`TermArenasEq`) and their level cells agree, and a trimmed store (`release_values` or `clear`) starts from the empty ghost with the same key. An empty initial verdict map admits `seed_pool_fresh`; for a nonempty seed, transport `HolderOK` for the copied verdicts. In the generated join loop, `join_abandoned_frameP` uses `waitOutcomeP` at each handle. With a returned store, `settle_worker_outcomeP` and `pool_settle_push` restore the pool predicate. Without one the pool stays as it was. Both paths use `ActiveBatch.retire_store` and the loop ends with zero workers outstanding.

**Dispatch and recheck.** The cold recheck in `settle_batch_exitP` reaches `check_one_phys_frameP` through `recheck_phys_frameP` and `recheck_run_phys_frameP`. The dispatched worker reaches the same proof through `work_run_soundP`, the cursor or shared worker loop and `check_positions_phys_soundP`. In `check_queued_with_order_simP`, `dispatch_batch_phys_frameP` splits the returning dispatch at the worker count. `ActiveBatch.of_dispatch_init` starts with zero outstanding worker leases after the freeze and snapshot. `dispatch_loop1_phys_frameP` handles one worker and `dispatch_loop3_phys_frameP` handles the other branch. Both carry the batch and the registrations through the consumed replies.

For a successful submission, `dispatch_step_workReady` gives `WorkReady` for the forked child and `work_run_soundP` gives `WorkRunsOK` for its work. For each job, `WorkReady` supplies the context and declaration name bounds. In the semantic proof, `workerTermClosed_lt_termLen` gives the optional value bound `dValBoundS` from the queued job’s closedness. Transport it along the fork for `workerDeclarationLoop_cert_coreP` and use the original bound in `DeclDerivesCert.restrict`. The telescope check obtains the type bound from its first packed read. `dispatch_handles_push` uses freshness to keep the registrations of earlier workers. Every dispatched handle has a registered item, and every item matching that handle satisfies `WorkRunsOK`. Settlement takes this fact and the active batch. If submission fails, `ActiveBatch.retire_store` retires the child that could not start. `join_abandoned_frameP` joins the workers already started, leaving zero worker leases. `releasedBatch_post` then supplies `FlushFrame` on the error exit.

### 4.1 Checker runs and retries

**Evaluator inductions.** Both exports use separate inductions over the 147 evaluator members for cancellation and for the worker frame. The worker induction preserves handles and names on each member’s own run, including a refusal that its caller catches.

**Cancellation.** In `EvalPollSimCancel.lean`, `l014_cancel_member_steps` supplies one proof per generated member. The dependent table `buildFin147` selects each proof by the member’s index. Applying `Body.mutual_spec` gives `l014_cancel_run`. On a legal cursor with `aborted = false` at entry, `CancelMemberPost` says that success leaves `aborted = false`. If the consumed prefix contains a true poll, the invocation refuses with `aborted = false`, `reached = some .Cancelled` and the `Unsupported` diagnostic from `limits.exceeded .Cancelled`. The first true poll is the last cancellation poll in the prefix. Other reads may follow it.

At a bind, split the replies at the cursor returned by the child. Success rules out a true poll in the child’s segment and gives the next call a clear abort flag. For example, in `infer_compound_loop1` the recursive call starts on the suffix left by inspecting the type and processing the selected Pi branch. A probe that recovers from exhaustion requires `aborted = true`, so it cannot recover from a true poll. Thus a successful invocation has only false polls in its segment. A later attempt or a separate native verification can still consume a true poll.

**The unit of proof.** Split each generated bind at the cursor it returns (`body_bind_ok`, `body_prefix`, `allReplies_suffix`). Keep the same owner, actual terms, store and unread replies for the continuation. Inside the pool use the legal segment supplied by `SimpleReplies`. Induct on the returning loop run, so a retry uses the induction hypothesis on its continuation without assuming that retries terminate. In `L/Stateful/FlushP.lean`, the successful worker checks depend on the receipt proof in [V10](host-native-refinement.md#stateful-receipt-interpretation). The physical job frame and query simulation both depend on the open engine proofs in `EvalPollSimWorkerSpecs.lean`, including weak-head reduction for the telescope and the weak-head query.

**One typed check.** On the final attempt, `workerDeclarationLoop_cert_coreP` uses the successful result of `finish` to recover a successful generated `check_typed` run. `workerCheckTyped_certP` gives the engine postcondition and declaration certificate for that run, including the telescope, theorem level test and optional value check. The loop converts the certificate with `declCertificate_to_derivesCert`. Each enclosing retry uses `DeclDerivesCert.restrict` to bring the certificate back to that attempt's input terms. `check_declaration_soundP` restricts it from the fork to the input terms. At calls of the evaluator use `evaluator_twin_spec` (`L/Nbe/Physical/Knot.lean`) under the world and engine invariant and its specializations such as `engine_infer_soundP`, `engine_eval_soundP`, `engine_sort_level_soundP` and `engine_conv_types_soundP`. Lift these results through the surrounding loops and `diagnostic::verdict`, then interpret the certificate at the queued entry's cut. For example, `eval_term_specP` in `L/Nbe/Physical/EvalApp.lean` takes the evaluator contract at every legal cursor and splits the generated wrapper at the call to `eval`. The wrapper proofs and the physical frames for both verdicts are separate obligations.

**Use of source lemmas.** For a subcall outside those contracts apply the producer rule of [M3 §1.7](stateful-layer-m3-inductive.md#17-run-premises-on-the-block-route). A source proof about a polling path, such as `check_typed_sound`, requires a simulation covering that path, including its wrappers. Establish that all polls in the subcall's consumed prefix answered `false`, supply the physical transfer premises for its other reads and borrows, and relate the returned states up to `budget.cancel` alone. This preserves the remaining budget, `reached`, probe and failure state, `wanted`, caches, stores and result. This route depends on the sealed false load and the simulation proof of §1.7. Legality and the final `wanted` test alone give no such simulation. For a true poll use the contract of the actual run, including the state returned on refusal. Prove any propagation claim locally, establishing `aborted = false` where required from initialization and the probe transitions. The direct evaluator contracts need no all-false premise.

**Outputs of the false-poll simulation.** In the `Body.mutual_spec` induction start each member on inputs related by `EqModToken` and prove `OutEqModToken` for its generated and source results. For 145 of the 147 members this is the same structural comparison as on inputs. Match constructors of `Result`, `Option` and `Sum` so the next bind takes the same branch. Compare payloads and product fields recursively. Require equality on ordinary data. On a budget compare `left` and `reached` exactly, allowing only `cancel` to differ. Apply that comparison inside an engine and require equality on every other field.

Twenty members return a `Sum`. Even an empty range in `probe_spines_loop` returns `Sum.inl (decided, e)` with the input engine, so equality of the whole sum would require equal input tokens. On `inr` the loop returns the engine fields separately, including the budget. Prove that the caller rebuilds related engines from these fields and sets both probes to `none` (`generated/Kernel/Funs.lean:45035-45057, 45211-45256`). The range writebacks in the six loops that return one are identity functions and agree exactly.

The two exceptions are the `call_mut` members of the `conv_pis` and `conv_lambdas` closures. For each closure type compare `(v, v1, e, i)` by equality on the two values and the saved binder depth, and by `EngineEqModToken` on `e` (`generated/Kernel/Types.lean:1774-1778`). Each member returns `(r, c, back, back1, back2)`. Require equal verdicts `r` and compare the entire closures `back2 c` and `back2₀ c₀` by that same four-field relation, applying each side's third writeback to its own returned closure. This follows from the loop result because `back2` takes the engine from its argument and the other fields from the input. The first two writebacks capture the input engine and can differ as functions. Both wrappers discard them, take the engine from the third field of `back2 c` and restore the input binder depth `d`, giving the ordinary verdict and engine comparison on return (`Funs.lean:46031-46039, 46146-46169, 46191-46199, 46309-46332`).

**Premises at a checker call.** Use `Body.eval_truncate` (`Host/SessionPoolBody.lean`) on the actual run to obtain `q = used ++ rest` and the same result on `used` with empty remainder. Restrict legality to `used` and split `AllFalsePolls` from `HasTruePoll` there. Keep `rest` for the caller. At `with_safety`, `new` and `continuing`, a live context requires `FlatBaseOK` for the entries of any flat name map read by `Known::new` (`nbe.rs:1913`, `synthetic.rs:120-126`). Supply it from the physical environment. A captured context copies its known names.

For a session at the recorded M3 input, open `split.core.table` and apply `RepPhysFailed.of_core_frame` to the entry physical facts, the exhibited `RepStoreCore` and `split.packed`. Match `en.t` and `en.env` to the recorded input. When `en.s` is the recorded store, `EvalTransferWF.of_repPhysFailed_storeInv` uses the witness in `split.storeInv` for `ArenaWF en.s.u.levels` and `LevelMapFlatOK en.s.u`. Prove these facts anew for a fresh store and transport them through initialization and subsequent runs for the store actually passed. This step needs no idle view. At worker and query calls use the corresponding physical invariants of the fork or settled input and the current attempt’s store. Supply §3.1’s raw name premises only for calls that use the name theorem.

**Open checker proofs.** Lift the evaluator induction through `whnf` (including reduction and `certify`), `infer`, `defeq`, `infer_sort`, `ensure_sort`, `pi`, `checked_local`, `is_prop` and each polling `telescope` callback and loop, including `telescope01check_ctorclosure`. In particular `infer_sort` uses `infer_term` and `level_of_sort` before exporting the level (`check.rs:341-352`). Prove the simulation, cancellation and name results for the paths using each, with separate physical frames on both exits. Use row T for `bind`, `local` and the transfer-only telescope instances.

For the recorded M3 path carry `aborted = false`, `native = .Recorded`, `wanted = none` and `probe = none` from initialization across preceding successful calls at the checker boundary. Equality modulo the token compares two outputs and does not by itself propagate these input facts. At a cancelled heartbeat prove that the probe recoveries, signature fallback, diagnostic handlers and surrounding callbacks cannot resume ordinary checking before refusal. A returned error and a set `reached` do not establish this control flow or fix the final diagnostic. Only where that propagation is proved does acceptance exclude a true poll in the segment. The run frame must independently carry the terms, store, environment and context needed by the enclosing stage.

**A worker attempt** (`check.rs:18-63`, `limits.rs:85-139`). Start a fresh engine on the current fork and store with the captured job context. Enable native requests, set the recursion limit and install `Budget::from(job.limits)` with `reached = None`. Split off `check_typed`, then `finish`, `wanted` and `into_parts`. A true poll sets `reached` to cancellation. A later false poll with budget left can succeed, but it does not clear a reached limit. Show that the attempt preserves a set limit through to `finish`, which overrides the local verdict with an error whenever a limit is set. Only on the final `wanted = None` branch does a successful declaration imply a successful typed check and `reached = None` for this attempt. On that branch `workerDeclarationLoop_cert_coreP` applies `workerCheckTyped_certP` and returns the certificate used by `check_declaration_soundP`. The diagnostic re-execution after an ordinary value-check error stays inside `check_typed` and skips `Unsupported` (`check.rs:97-110`).

**The worker frame on both verdicts.** `check_one_phys_frameP` extracts the consumed part of the legal cursor for `check_job` and applies `check_job_phys_frameP`. The latter selects the store with `Store.for_context_src`. From `workerSelectedStore_seed` it gets the fork's environment, generation, holder and store interpretation. For `safeNat` it uses the authorization's `NativeMatch.natReservedOK` with that environment and the captured known names. `nativeVerify_nat_rowsP` supplies the underlying Nat row facts. The physical job proof takes neither `RepRows` nor `SafeRowsFor` as a premise. It applies `workerDeclarationLoop_full_postP` to the generated loop run, including attempts whose verdicts are discarded.

For each attempt `workerDeclarationLoop_full_postP` applies `check_typed_worker_phys_runP` (`WorkerPhysWiringP.lean`) directly to the configured engine. Its premises are `EvalTransferWF`, `EngineTermsPhysOK`, legality and the generated run with its actual remainder. The loop obtains the physical facts from `engine_new_terms_phys_ok`, including the frozen prefixes and failure invariant. For `EvalTransferWF` it uses the fork’s `LevelMapBaseOK` for `termLevelMapFlat`. The universe equality from `workerEngine_new_phys_fields` transports `LevelArenaWF.mem` and `StoreClearable.uFlat` from the incoming store. The hint fields `headsFlat` and `prevFlat` rule out flat mutable hint maps. `EnvOK` supplies the name arena and the declaration and name maps.

The checking snapshot leaves `name_intern` empty. Supply the fields of `WorkerEngineNamesOK` using `FlushNameKeysOK`, the environment rows and name bounds, `TermNamesIn` and the captured context and known-name bounds. The value slot and universe equalities from `workerEngine_new_phys_fields` transport both parts of `StoreNamesOK`. Its parameter equality and `cloneVec_u32_val` identify the parameter list with `job.decl.params.val`, whose bounds come from `DeclNamesIn`. Its final conjunct gives `en.failure = none`, so the initial failure name bound holds vacuously. Carry the name bounds through each call, including any failure it records. Combine them with `StoreTermsIn` for `CheckJobPost.store`.

**Worker engine frames.** `WorkerPhysWiringP.lean` proves `engine_check_telescope_worker_phys_runP` by following the packed Pi spine, folding the universe levels in reverse and restoring the pending diagnostic when the fallback sort fails. It uses the frames for inference, evaluation and weak-head reduction. The same module proves `engine_check_value_worker_phys_runP` by following the lambda and Pi binders and checking pending domains. Neither frame requires a caller-supplied expression bound. The declaration worker uses `engine_infer_worker_phys_runP`, `engine_eval_worker_phys_runP` and `engine_conv_types_worker_phys_runP` from `EvalPollSimWorkerSpecs.lean`. For read-back it uses `engine_quote_worker_phys_runP` from `WorkerVerdictPhysP.lean`. Their callers split each subrun with `body_prefix`, restrict legality to the consumed replies and use `body_truncate` to obtain the run with empty remainder. Both poll replies are allowed. Each theorem owes `WorkerEnginePhysRunPost` on both exits, including cancellation. This keeps `EnginePhysRunPost` and its `TermsPrefix`, transports `WorkerEngineNamesOK`, reestablishes `EvalTransferWF` and preserves `NamesKey.of`. All these calls except `quote` preserve the terms exactly. For `quote` preserve the string arena and bound the returned expression on success.

**Mutual induction on the worker run.** For evaluation, inference, type conversion and weak-head reduction, unfold the generated entry and apply `worker_run`. Its `workerSpec` records the consumed prefix and, given cursor legality and the fixed input fields, the fixed output fields and three frame implications. Instantiate the physical, name and key predicates on each member’s input and output tuples. The execution premise comes from the actual body evaluation. For a recursive call use the induction hypothesis at the returned engine and pass legality to the next call on the unread suffix. In `worker_member_steps`, the dispatcher uses `buildFin147` to select the proof for each generated member by name. Each proof has the input and result types of that member.

For example, `Worker.Engine.iota` reads the declaration at the supplied name. In the recursor case, `nbe.Engine.decl.names_kept` gives `DeclNamesIn` for that declaration. Its recursor clause bounds the inductive name needed when processing the major premise. The proof carries the frame through literal expansion, rule selection and the constructor checks. A cache hit supplies the value of the rule’s right-hand side. On a miss, the proof uses the source equation for `subst_root` and the induction hypothesis for `eval`. Both paths carry the resulting frame into `apply_many`.

The private induction preserves the full engine key `(env, known, context, params, locals)` on either verdict. A continuation can capture these fields separately. Passing the entire equality to the next member supplies the premise of its generated key frame. At the worker boundary `same_names_key` projects to the first four fields for `NamesKey.of`. The exported worker frames require no equality of the two `locals` vectors.

At each of the four entries, `worker_fixed_post` combines exact term preservation with the name bounds shared by full engines and checking snapshots. Environment equality transports each engine’s own key invariant. No inference input bound is required by this frame. Keep the bounds used independently to justify the successful check and query answer.

**Diagnostic quotation.** Induct on the runs of the four quotation members. For a binder, use `engine_lam_domain_worker_phys_runP` and quote the domain. Introduce a fresh value, raise the binder depth and use `engine_apply_worker_phys_runP` or `engine_instantiate_worker_phys_runP` to obtain the body value. Each of the three frames applies `worker_run` to the actual call and leaves the terms unchanged. Restore the binder depth before recording a body failure or constructing the lambda or Pi node. Pass the bound on the accumulated expression into the application loop and recover it on each continuation. Combine the physical frame and name preservation into `WorkerEnginePhysRunPost` on either verdict. Quotation may extend the terms. Preserve `TermsPrefix` and equality of `scope.strs` on both verdicts. For `.Ok e` also show `e.val < termLen en'.t.scope` at the returned engine. The recorded-mode simulation alone cannot justify an on-demand worker with a pending verdict request.

The diagnostic loop uses `engine_ty_value_worker_phys_runP`. A value returns with unchanged engine. A term delegates to `engine_eval_worker_phys_runP` without a caller-supplied expression bound. The returning run itself gives that bound on either verdict by `engine_eval_bound_of_run`, using the view and packed-cell reads before the poll. Keep `TyAt` unchanged. The physical predicates alone permit an unchecked cached `prop_val` (`nbe.rs:3152-3154`), so derive any further handle bounds from the evaluator invariant or the actual reads. On the theorem branch of `check_typed`, `engine_is_level_zero_worker_phys_runP` applies `level_eq_src` with `EvalTransferWF.storeLevelsWF`. The cache cases of §3.2 Step 5 give the frame and term equality. The separate proof that a true result denotes level zero uses the level read and the evaluator invariant.

**Worker composition.** The loop uses three results about the same `check_typed` run. First, `workerEngine_seedP` and `workerEngine_config_inv` give `Inv` and `OuterOK` to `workerCheckTyped_store_postP`. It applies `workerCheckTyped_frameP` and recovers `CheckedStoreOK`, the term prefix, `MapKeep`, `LevelMapBaseOK`, the environment invariant and declaration closure. Second, `check_typed_backingP` gives `TermsBackingKept`, which combines with the prefix in `HintIndexOK.of_backing_prefix`. Third, `check_typed_worker_phys_runP` gives the engine frame, string arena equality, the UTF-8 implication and the error clause under the initial worker name bounds. Applying its name implication gives the returned term and store name bounds. Together with the frame's `StoreTermsIn` this supplies `CheckJobPost.store`.

**The worker verdict frame.** On a type error, `check_typed_worker_phys_runP` distinguishes a diagnostic retained by `type_expected` from a new error without storage. On the value path, `check_decl_value` returning `Ok(true)` completes the value check and `Err(Unsupported …)` propagates immediately. On `Err(Invalid …)`, the diagnostic recheck uses the returned engine for `infer_term`, `eval_term` and `types_agree` (`check.rs:97–147`). Agreement returns the original error with its storage facts. Disagreement and `Ok(false)` both lead to `infer_term` followed by `read_back`. Each failing subcall supplies its own error and frame. Successful read-back creates a fresh `DeclTypeMismatch` without storage. The inference frame applies directly to the legal segment of each call. The successful declaration certificate uses its own value bound.

The engine theorems stop before verdict processing. `composeVerdict` applies `diagnostic_verdict_phys_frameP` (`WorkerVerdictPhysP.lean`) at the returned engine on the legal suffix. The checking snapshot supplies `FlushNameKeysOK`, while the source theorem `diagnostic_verdict_phys_frame` requires `NameKeysOK`. The generated proof leaves a successful result and engine unchanged. On failure it takes the recorded failure. A pending native request gives a stop error without storage. Otherwise `workerException_physP` carries the frame through `ty_value`, `quote`, level export, `instantiate_levels`, `subst_many` and diagnostic node construction, including failed diagnostics that start another iteration. At the first attachment `error_attach_phys_frameP` uses the physical and name facts of that intermediate engine.

With `wanted = None`, the loop returns the result of `finish`. The proof of `budget_finish_error_post` keeps the typed error facts if no limit was reached. A reached limit overrides the local verdict with a fresh error without storage. For `CheckJobPost.error` and `errorStrings`, `check_job_phys_frameP` applies `workerDeclarationLoop_full_postP` once to the declaration loop run. The loop's consumed prefix gives the legal suffix for formatting. On an error verdict, `declaration_error_format_postP` takes the loop's physical, name and error facts and the actual shaping and outer attachment runs, advancing legality after shaping. This covers cancellation and errors whose original storage survives formatting and attachment.

Use `TermStringsUtf8 t` at declaration entry for both the loop's error and the returned error, as required by `CheckJobPost.errorStrings`. Carry string validity through the attempts to the first attachment. When formatting retains an error with storage, carry its entry-relative implication through the outer attachment. When the outer attachment builds storage, it reads the loop's final terms `out` and writes a fresh private target. Start with `termsNewStringsUtf8` on that target and preserve validity through the import. Prove `CheckJobPost.strings` separately for the worker's returned terms.

**A native retry.** On a missing on-demand verdict, `native_arithmetic` sets `wanted = Some(op)`, calls `budget.stop()` and then takes a heartbeat (`nbe.rs:4258-4262`). Even a cancelled heartbeat here leads to a retry. The reported error need not identify the heartbeat. `diagnostic::verdict` takes the failure and substitutes the native-stop error when a verdict is wanted, and `check_telescope` can restore an earlier error after a failed diagnostic sort check (`nbe/diagnostic.rs:349-367`, `nbe.rs:6713-6725`). With `Some(op)` the loop discards the attempt's verdict and runs `native::authorized` on the returned terms and verdict map. The loop applies `workerAuthorized_stepP`, which uses `authorized_verdictsP` and `native_authorized_backingP` (§3.2 Step 6) on that same subrun, including verification on a miss. For either Boolean result it writes back the returned map and transports names, store bounds and string validity using the preserved term arenas and level cells. It rebuilds the holder, store interpretation, environment, closure and hint facts for the next attempt on the legal suffix. The new engine starts with a fresh probe, request and budget. Both backing relations compose across the attempt, authorization and recursive call on either final verdict.

**Entering a query** (`parse/query.rs:54-99`). The session and module wrappers for `whnf_under`, `infer_under` and `is_def_eq_under` apply `query_simP` to the generated query run. An invalid parameter or operand handle gives `beforeFlush` with the input unchanged. The proof splits the flush replies from the same run and uses `poolHandleFrame` with `flush_balanced` for `flush_with_order_simP`. A refusal there gives `inFlush` with the flush frame and `transaction_failed = true`. Success gives the flushed model, its invariant and the empty job list.

A duplicate parameter, free local or failed string check gives `afterFlush`. The two operands of `DefEq` share the string flag. `query_checkStringLiterals_step` applies `check_string_literals_src` and `check_string_literals_flag` on each returning check. Only `string_package` can change, and a true flag stays true. `flushInput_stringFlag` gives the updated `FlushInput` and `FlushFrame` even if the check refuses. On success a string in either operand implies that the flag is set.

To call `query_loop_simP`, `query_simP` obtains the live known names from `query_liveKnown_src` and the initial store from `query_withVerdicts_src`. `query_store_verdicts` supplies the receipts and holder invariant. Use the same store for `QueryState`, with `with_verdicts_storeInv`. The loop takes the legal replies of its own segment, the distinct denoted parameters, operand bounds and absence of free locals. The string check runs before the loop. Both exits compose the loop frame with the earlier growth. A refusal gives `afterFlush` at the loop’s returned state. For an answer the proof uses the input bounds for the operands, transports their denotations through that growth and uses the output bound for a returned term. A conversion answer denotes the returned Boolean. `QueryLoopPost.answer` supplies the judgment for the same query and answer.

**A query attempt.** `query_loop_simP` inducts on the generated loop run. Each attempt creates a checker with a fresh local context, `Context::LIVE`, an unlimited budget and on-demand mode. Even this budget polls. On either verdict, `query_answer_frameP` in `QueryLoopP.lean` gives the term prefix, backing, map and packing facts, string arena equality and the returned engine’s physical invariants. It bounds a returned term. When the checker requests a native verdict, its `QuotePost` gives the store invariant for the retry. For weak-head reduction, `workerWeakHead_physP` applies `engine_whnf_worker_phys_runP` to the consumed run before applying the diagnostic frame to the suffix. It uses the same worker induction as the telescope.

The loop reads `wanted` and recovers the terms and store from `into_parts`. With `Some(op)`, it discards this attempt’s verdict. On the same authorization run, `queryAuthorized_stepP` applies `authorized_verdictsP` and `native_authorized_backingP`. It restores `HolderOK` and the store invariant for the returned verdict map. Either Boolean result permits the recursive call with the updated terms, `QueryState` and legal remaining replies. `queryLoopPost_of_step` composes the frames across that call. With `None`, the loop returns this attempt’s answer or refusal directly. There is no `finish` call.

**A successful answer.** For every successful final attempt, restrict legality to the replies consumed by `answer` and apply `body_truncate` to that run. `query_answer_soundP` proves `Model.Answers` on the generated Twin body for arbitrary legal poll replies. It uses `parse_query_open_src` for opening and, where required, `parse_query_check_levels_src` and `checker_bind_transfer` for level checking and rebinding. In `QueryQuoteSoundP.lean`, `reduce_soundP` and `infer_soundP` use `workerQuote_soundP` for readback. The proofs in `Query.lean` interpret the returned term separately for zero and positive binder counts. For conversion, `checker_defeq_trueP` supplies the positive judgment. A false answer asserts no inequality.

**Opening and reclosing.** For weak-head reduction under binders and for true conversion, the proof has two raw readings of each operand body. One reads the written body under the telescope. The other reads the result of substituting the fresh local identifiers for its bound variables. At depth zero, `exprDenotes_openFree_aux` relates these readings and preserves `ExprProjTeleOK`. For distinct identifiers, `extendFreeStack_none_getElem` shows why the stack takes `ids.reverse`. It maps `ids[p]` back to telescope variable `p`. For conversion both bodies use the first operand’s telescope. The opened bodies have `maxBound = 0`, so `avoids_of_maxBound` gives `Avoids` at every index.

Inference under binders obtains the operand reading from the checker. The query guard excludes free variables in the written body, so `closeStack_substBlock_free` recovers that body when the opened locals are closed again. In `Check/QueryReclose.lean`, `exprDenotes_reclose` transfers the reading and projection evidence back to the written body. Both inference and weak-head reduction use it on the returned body as well.

**Interpreting a positive receipt.** Keep the verifier run and its store frame on the actual retry inputs. `check_declaration_soundP` applies `WorkerSoundP.worker_declDerivesCert_sound` at the deferred entry's cut. To supply `ConeNativeVerified`, the helper calls `nativeMatch_verifiedClosed` directly with the worker mask of [V10](host-native-refinement.md#stateful-receipt-interpretation). The mask keeps the job's cone and every undeclared handle. This gives `KnownClean` even for a resolved builtin without a row, while an off-cone declaration such as `And` has absent support. In `queryConeNative` use the false mask and prove closure from `EnvOK` at the final attempt. Both callers supply the mask premises and prove `hkeyInj` locally for the literal support names. The physical frame alone gives no `VerifiedClosed` proof.

**S0 literal checks and S7 dependency walks.** On a legal cursor, `parse.Input.check_string_literals_src` (`Transfer/Twin/StringSchemaM4.lean`) and `parse.Input.check_dependencies_src` (`Transfer/Twin/InputDependencies.lean`) give the source verdict and the same returned input, including any flag and memo writes. At each call supply `ArenaWF` for `packed`, `extra`, `level_args`, levels and names. Supply `FlatBaseOK` for the entries of the name and declaration maps wherever flat and for `views.closures` when a view is current.

For a session, `RepPhysFailed.unpacked` excludes flat name and declaration maps. `BlockViewReads` has one field, `closures`. The absence of a current view in `ViewsIdle` discharges its condition. For a module, take the arena facts through `RepPacked.terms.phys` and `keys.keys`, and use `nameMapFlat.flatOK` and `declsFlat.flatOK` for the maps. `RepViews.viewsBases.2` backs the closure table. For the separate copy-name screen take the backing of the name keys and names. The local lookup and both copy-map reads use the `PairU32U32` decoder argument in [plan §4](stateful-layer-plan.md#transfer-obligations). Transport these facts to the actual input of each subrun.

For `.Generated`, `check_block_literals_runP` takes `RepStoreCore`, `BlockViewReads`, `LiteralAdmission` and the legal run. It gives the block equation on either verdict and preserves admission on acceptance. Only `string_package` can change. When the flag becomes true, `string_support_receipt_lit` uses the name tables and successful support check to establish the fixed spellings. The safe, nonpartial row witnesses for `StringPackageOK` remain a separate obligation. On a cache hit transport the entry witnesses. At S7 transfer the validation suffix in `check_block_with_store_run_frame` and use the neutral source frame of [M3 §1.8](stateful-layer-m3-inductive.md#18-the-checked-block-without-the-idle-views). On either verdict preserve the dependency memo and undo invariants at the state actually returned, including any terms written by builtin validation.

**Shared checker entry.** For [M3 §1.8](stateful-layer-m3-inductive.md#18-the-checked-block-without-the-idle-views) project the evaluator reads from `RepStoreCore` at the recorded input. `EvalTransferWF.of_repPhysFailed` handles the unpacked session. For a packed input use `TermsPhysOK` and `NameKeysOK` for the store and arenas and supply the flat entry bounds of the level, declaration and name maps. The term frame carries `HintBasesUnpacked` separately. Supply the actual checking store’s universe facts separately as above. Rebuild the reads at each stage, including the borrowed declaration map inside the save and the restored map afterwards. Each refreshed context needs its own resolutions. The run proof must still establish both-exit physical preservation and propagation through the callers after a cancelled heartbeat. Neither follows from comparison modulo the token.

**From a returning checker to the next stage.** At each ordinary boundary prove `RepStoreCore` for the table left by the run and compose `BlockPackedFrame` from the entry, on either verdict. An evaluator frame covers only its own writes. The enclosing stage still has to frame name creation, declaration updates and the journal. Recover `InputUnpacked` from the entry and the fourteen flat equalities, and `freshBase` from `Layered.Stateful.TermsBackingKept`, only in the session specialization. The module uses those equalities to identify the packed image. The saved declaration interval replaces `Unleased` by the actual save mode and separate name and term leases. In the zero-rank scratch interval use the name-blind term frame until rewind restores the checkpoint's name bounds ([M3 §2.4](stateful-layer-m3-inductive.md#24-the-intra-call-invariant)).

For `input_context_envOK` and `cached_context_names_in`, supply `NameMapTotal` and `SpellingRouteTotal` separately from the transfer reads. The session has an unpacked name map and idle views. The module has total packed name lookup, an unpacked local map, owner lookup at every key and an occupied closure row when a view is current. Transport total lookup through name insertion. For the route use unchanged views from `BlockFrame` together with equality of the fixed spelling lookups. `CacheTrack.start` takes these facts with the cached context and row and name tables. Reuse `CacheTracked.total` and `.route` where tracking proves the fixed lookups are preserved. A refresh must establish the new cache even when the generation is reused.

Carry the unchanged views, root, root view and transaction through `add_typed`. On either exit the storage and journal proofs must preserve the caller’s backing, the saved prefixes and the memo restoration equations. The session rebuilds `IndFailCore` on refusal from `RepPhysFailed` and the old `allRows` witnesses. The [module proof](stateful-layer-m6.md#checking-an-inductive-declaration-in-a-view) preserves packed storage and the old effective rows through refusal, including masks. Neither refusal proof requires `EnvOK` at the failed output.

# Reproducing the Aeneas Extraction and Unified Lean 4.36.0 Refinement Workspace

`kernel/verification/refinement/` is the unified Lean `v4.36.0` Lake workspace that builds the Aeneas-extracted Rust kernel (`Kernel`), the verified metatheory and Lean value kernel (`Metalean`, required by relative path `../metalean`), and the handwritten proofs (`LeapRefinement` and `Layered`) together without modifying `kernel/verification/metalean/`.

- Generated output lives strictly under `kernel/verification/refinement/generated/` (marked `generated/** linguist-generated=true` in `kernel/verification/refinement/.gitattributes`).
- The two proof libraries live under `kernel/verification/refinement/src/` and `kernel/verification/refinement/layered/`.

## 1. Toolchain pins

- **Rust toolchain (for Charon):** `nightly-2026-09-17` (`rustc 1.100.0-nightly`) with components `rustc-dev`, `llvm-tools`, `rust-src`, and `miri`. Charon pins this toolchain and runs cargo with it through rustup:
  ```bash
  rustup toolchain install nightly-2026-09-17 -c rustc-dev -c llvm-tools -c rust-src -c miri
  ```
- **Charon:** `zksecurity/charon-pp` at commit `90d3f8dc4cce1bfc0be93af508ead6afee833492` (`charon 0.1.308`, branch `leap-kernel`, merged into `main` at `96017cc4be41cdf2eea9f10b42c38c47f7874353`). Adds 5 commits over upstream `AeneasVerif/charon` `a58d159210b3a36fedeaba4437bda896a8b12f0d` for `&mut`-capturing closures and `--monomorphize-mut` partial monomorphization.
- **Aeneas:** `zksecurity/aeneas-pp` at commit `9197b3f6554f9e376013ce15a65cf3917d6ff401` (matching `kernel/verification/refinement/lakefile.toml`, `subDir = "backends/lean"`, reachable from `main`, 134 non-merge commits over upstream `AeneasVerif/aeneas` `d1e177bb9fdc17fa62e730d524ac905ba19776ed`). That revision's `charon-pin` points to `90d3f8dc4cce1bfc0be93af508ead6afee833492`. Build the `aeneas` binary from that same revision; `translate.sh` refuses any other.
- **Lean + Mathlib:** `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0` (matching `kernel/verification/metalean/lean-toolchain`).

The Aeneas fork's standalone Lake configuration defaults to Mathlib `v4.36.0-rc2`. When building from `kernel/verification/refinement`, Lake uses the root manifest's direct Mathlib dependency (`inputRev` of `v4.36.0`, `inherited = false`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

To verify the resolved Mathlib revision, run `lake env printenv LEAN_PATH` inside `kernel/verification/refinement` (pointing under `../metalean/.lake/packages/mathlib`) and check `git -C ../metalean/.lake/packages/mathlib rev-parse HEAD`.

## 2. One-command extraction and build

Requires ~7 GB RAM (run at most one `aeneas` process at a time on a 15 GB machine):

```bash
cd kernel/verification/refinement
lake env true   # clones the manifest's pinned Aeneas checkout, whose charon-pin translate.sh checks Charon against
cd -
CHARON=<charon> AENEAS=<aeneas> kernel/verification/aeneas/extract-refinement.sh
cd kernel/verification/refinement
lake build
```

The script takes no commit argument. It copies the working tree's `kernel/src/**/*.rs` files, `kernel/Cargo.toml`, `kernel/Cargo.lock`, and `kernel/build.rs` into a temporary directory (failing on any symlink or non-`.rs` file under `kernel/src`) and extracts from that copy with `-Coverflow-checks=no` and no Rust patches. It builds a private Miri sysroot for the pinned Rust host target and passes it to Charon through `CHARON_MIRI_SYSROOTS`. Extraction stops before translation if Miri setup fails or the standard library is missing.

## 3. What `extract-refinement.sh` produces

1. Runs `translate.sh`: Charon on the whole crate with the item selection of `selection.txt`, the boundary checks on the drop-elaborated MIR and the opaque sources, then Aeneas. Aeneas's output is final: no script rewrites it.
2. Copies `Types.lean`, `Funs.lean` and both external declaration templates into `kernel/verification/refinement/generated/Kernel/` and checks the templates against the reviewed external declarations and models.
3. Writes `kernel/verification/refinement/generated/Kernel/Generated.stamp` recording `patches none`, `mode whole`, the sources digest (every `.rs` file under `kernel/src` in bytewise name order plus `Cargo.toml`, `Cargo.lock`, `build.rs`, `translate.sh`, and `selection.txt`), the `translate.sh` digest, the generated digest, the Charon version, the Aeneas revision, and the Lean toolchain. `audit/check-image.py <revision>` recomputes all three digests against the committed files.
4. Refreshes the elaborated closure inventory for the new image: builds `Kernel`, `ReleaseAudit.Dependencies` and `LeapRefinement.Fixpoint`, runs `scripts/dump_m1_deps.lean` at 20,000 heartbeats, and runs `scripts/generate_inventory.py` on its output.
5. Refreshes the generated host files in dependency order (`pagekinds`, `instructions`, `rules`, `bodies`, `boundary`, `pure`), rebuilds `LeapRefinement.Host.DerivePagesRel`, and reruns `scripts/gen_pages_rel.lean` at 20,000 heartbeats to regenerate `TwinPagesRelCore.lean` and `TwinPagesRel.lean`.

## 5. Extraction controls and micro-pass audit (`aeneas-pp @ 9197b3f6`)

Every extraction via `extract-refinement.sh` first runs `check-two-read-control.sh` against the pinned `CHARON` and `AENEAS` binaries, checking that two consecutive identical calls both directly to an opaque function (`two_opaque_reads`) and through a transparent wrapper (`two_wrapped_reads`) remain two distinct monadic binds in `Control/Funs.lean`.

Two Lean-printer flags (`src/extract`, `src/Translate.ml`) shape the emitted output after the micro-passes while leaving the pure terms audited below unchanged:

- **`-lean-factor-mutual Kernel.Monotonicity`:** Emits the 147-member evaluator group as one explicit fixpoint pack built from `Kernel.Monotonicity` (open bodies, `aeneas_fix%`, and per-member `derive_fix_eq`). The seven other mutually recursive groups stay Lean `mutual` blocks, and singleton recursive definitions keep `partial_fixpoint`.
- **`-lean-seal ITEM`** (one per `seal` line in `selection.txt`): Emits `ITEM.source`, an opaque `ITEM.sealed` with its projection, `ITEM` through the sealed value, and `ITEM.eq_source`.

Complete audit of `src/pure/PureMicroPasses.ml` (`passes` lines 13–244 and post-list stages lines 397–601) in `zksecurity/aeneas-pp @ 9197b3f6554f9e376013ce15a65cf3917d6ff401` under the `translate.sh` flags (`-backend lean -split-files -strict-joins -loops-to-rec -filter-trait-methods -sequential -subdir Kernel -namespace Kernel -lean-factor-mutual Kernel.Monotonicity`, plus `-lean-seal` flags; Lean config in `src/Main.ml:542–552` and `src/Config.ml:217,286,301,315,329,344,355,371`).

Columns record whether each pass can **Add**, **Remove**, **Merge**, or **Reorder** monadic binds (`Let (true, ...)`) along an execution path:

| # | Line | Pass / stage | Active | Add | Remove | Merge | Reorder | Mechanism & source lines |
|---|---|---|---|---|---|---|---|---|
| 1 | 17 | `compute_pretty_names` | yes | no | no | no | no | Renames `POpen` binder basenames only (`PureMicroPassesPrettyNames.ml:493–537`). |
| 2 | 22 | `remove_meta_def` | yes | no | no | no | no | Strips `Meta` AST wrappers only (`PureMicroPassesGeneral.ml:7–8`). |
| 3 | 24 | `inline_anon_const_initializers` | yes | no (inlines) | no | no | no | Inlines zero-arg promoted anonymous-const initializer bodies (`global_decl_is_anon_const`), flattening internal `Let`s in order (`PureMicroPassesGeneral.ml:4153–4198`). |
| 4 | 28 | `intro_target_feature_asserts` | no (`feature_gates=false`) | (yes if on) | no | no | no | Disabled (`Config.ml:371`); if enabled, prepends `massert (target_feature_enabled ...)` (`PureMicroPassesGeneral.ml:3325–3365`). |
| 5 | 32 | `unit_vars_to_unit` | yes | no | no* | no | no | Replaces `POpen` of `Unit` with `_` and any expression with `e.ty = mk_unit_ty` (pure `Unit`, not `Result Unit`) with `()` (`PureMicroPassesGeneral.ml:2329–2357`, L2345–2346). Never touches monadic binds (`Result Unit`), though would replace a pure `Unit`-typed call. |
| 6 | 35 | `intro_massert` | yes | yes (`massert`) | no | no | yes (`massert` only) | Rewrites `if b then e else fail panic` / `if b then fail panic else e` to `let _ ← massert ...; e` (`PureMicroPassesGeneral.ml:91–106`); hoists branch-leading `massert` above `if e0` as `massert (¬e0 \|\| e1)` / `massert (e0 \|\| e1)` (`L131–158`). `find_massert_let` (`L64–84`) only recurses through pure `Let (false, ...)` and returns `None` (`L71`) at any non-`massert` monadic bind. |
| 7 | 39 | `simplify_decompose_struct` | yes | no | no | no | no | Destructures single-variant structs via pure `Let (false, ...)` field projections (`PureMicroPassesGeneral.ml:195–299`, L241–295). |
| 8 | 41 | `intro_struct_updates` | yes | no | no | no | no | Converts full struct constructor `App` to `StructUpdate` (`PureMicroPassesGeneral.ml:318–394`). |
| 9 | 43 | `simplify_lambdas` | yes | no | no | no | no | Pure eta-contraction `fun x₁..xₙ => g x₁..xₙ ~~> g` (`PureMicroPassesGeneral.ml:404–445`). |
| 10 | 45 | `simplify_let_bindings` | yes | no | yes (`ok`, dead after `fail`) | no | no | Flattens nested `Let`s preserving order (`L610–615`); lowers `let x ← ok y; e` to pure `let x := y; e` (`L634–637`); drops unreachable continuation after `let x ← fail err; e ~~> fail err` (`L638–640`); splits pure tuple lets and simplifies identity lambdas (`L642–693`). |
| 11 | 48 | `inline_useless_var_assignments` | yes | no | no | no | no | Matches `monadic = false` only (`PureMicroPassesGeneral.ml:864,954`) and `inline_fun _ = false` (`L810`). |
| 12 | 53 | `unfold_try` | yes | yes (`From::from`) | yes (`Try::branch`, `FromResidual`) | no | no | Removes `let cf ← Try::branch r` for built-in `Result`/`Option` when `cf` is only matched in `Continue`/`Break` (`PureMicroPassesGeneral.ml:2561–2570,2735–2750`); unfolds `FromResidual::from_residual` (`L2571–2584,2752–2805`), dropping `Option::None` or `From<T,T>` and otherwise emitting `let e' ← From::from e`. |
| 13 | 55 | `apply_beta_reduction` | yes | no | no | no | no | Beta-reduces `(fun x => body) arg` on pure lambda arguments (`PureMicroPassesGeneral.ml:2813–2871`). |
| 14 | 58 | `eliminate_box_functions` | yes | no | no (pure `Box::new`) | no | no | Eliminates `diagnostic_item = Some "box_new"` (`Box::new x ~~> x`, pure; `PureMicroPassesGeneral.ml:2367–2391`). |
| 15 | 60 | `simplify_trait_calls` | yes | no | no | no | no | 1-to-1 rewrites `Clone<Box<T>>::clone`, `PartialEq<&A,&B>::eq`, `PartialEq<Box<T>,Box<T>>::eq` to direct inner impl calls, wrapping pure impls in `toResult` (`PureMicroPassesGeneral.ml:2412–2510`). |
| — | *(was 62 in `03c159c3`)* | *`simplify_duplicate_calls`* | **removed** | no | no | *(was yes)* | no | Removed in `2b744668` (`PureMicroPasses.ml` 2-line deletion; implementation at `PureMicroPassesGeneral.ml:724–763` is unreferenced). |
| 16 | 63 | `merge_let_app_then_decompose_tuple` | yes (`Main.ml:551`) | no | no | no | no | Absorbs immediately following pure `Let (false, tuple_pat, FVar v, ...)` into the preceding `Let`'s pattern (`PureMicroPassesGeneral.ml:3762–3837`, L3790). |
| 17 | 66 | `filter_useless` | yes | no | yes (narrow) | no | no | Drops unused monadic bind (`all_dummies`) only for `texpr_cannot_fail re` (syntactic `ok` chains, `PureUtils.ml:1560–1572`) or `texpr_failure_subsumed_by_cont re e` (repeated built-in array/slice index, `L1607–1627`, `PureMicroPassesGeneral.ml:1247–1261`). `simplify_let_tuple` (`L1025–1136`) drops ignored tuple slots only. Cannot drop opaque/user calls. |
| 18 | 82 | `simplify_let_branching` | yes | no | no | no | no | Factors branch-invariant tuple outputs of `Switch` into pure `Let (false, ...)` after the switch; preserves all `Let`s inside branches (`PureMicroPassesGeneral.ml:1328–1634`, L1562,1596). |
| 19 | 95 | `simplify_let_then_ok` (`ignore_loops=true`) | yes | no | yes (bind wrapper) | no | no | Right monad identity `let lv ← rv; ok lv ~~> rv` (`PureMicroPassesGeneral.ml:1650–1717`, L1697–1703). Keeps `rv` in tail position. |
| 20 | 98 | `simplify_lambdas (pass 2)` | yes | no | no | no | no | Same as #9 (`PureMicroPassesGeneral.ml:404–445`). |
| 21 | 106 | `decompose_loop_outputs` | yes | no | no | no | no | Expands tuple pattern binding a `Loop` output (`PureMicroPassesLoops.ml:1057–1101`). |
| 22 | 118 | `simplify_loop_output_conts` | yes | no* | no | no | no | Simplifies pure loop output continuations (`PureMicroPassesLoops.ml:323–780`); `rebind_loop` (`L448–456`) eta-expands a bare `Loop` into `let out ← Loop ...; break out`. |
| 23 | 122 | `apply_beta_reduction (pass 3)` | yes | no | no | no | no | Same as #13 (`PureMicroPassesGeneral.ml:2813–2871`). |
| 24 | 124 | `inline_useless_var_assignments (pass 3)` | yes | no | no | no | no | Same as #11 with `inline_loop_back_calls=true`; still `monadic = false` only (`PureMicroPassesGeneral.ml:864,917–924`). |
| 25 | 130 | `simplify_aggregates (pass 0)` | yes | no | no | no | no | Rewrites `MkS x.f₀..x.fₙ ~~> x`, struct updates from projections, and pure `Let (false, PAdt, FVar)` (`PureMicroPassesGeneral.ml:1734–1914`). |
| 26 | 137 | `filter_loop_useless_inputs_outputs` | yes | no | no | no | no | Removes unused loop inputs/outputs and identity backward continuations; preserves all `Let`s (`PureMicroPassesLoops.ml:1108–1750`, L1679–1732). |
| 27 | 148 | `apply_beta_reduction (pass 2)` | yes | no | no | no | no | Same as #13 (`PureMicroPassesGeneral.ml:2813–2871`). |
| 28 | 150 | `inline_useless_var_assignments (pass 2)` | yes | no | no | no | no | Same as #11 (`PureMicroPassesGeneral.ml:848–1013`). |
| 29 | 154 | `reorder_loop_outputs` | yes | no | no | no | no | Permutes loop output tuple positions only (`PureMicroPassesLoops.ml:1805–2290`, L1846–1850,1908–1918). |
| 30 | 158 | `loops_to_recursive` | yes | no* | no | no | no | Rewrites qualifying loops so `Continue` becomes a monadic recursive loop call (`PureMicroPassesLoops.ml:2602–2960`, L2777–2780); same dynamic call sequence per iteration. |
| 31 | 160 | `reorder_loop_inputs` | yes | no | no | no | no | Permutes loop parameter order only (`PureMicroPassesLoops.ml:2294–2445`, L2398–2401). |
| 32 | 162 | `let_to_match` | yes | no | no | no | no | Turns `Let` with multi-variant enum pattern into `Switch`/`Match` (`PureMicroPassesGeneral.ml:3843–4066`). |
| 33 | 163 | `flatten_struct_updates` | yes | no | no | no | no | Flattens nested `StructUpdate` and projections of `StructUpdate`/`AdtCons` (`PureMicroPassesGeneral.ml:1932–1998`). |
| 34 | 175 | `simplify_aggregates` | yes | no | no | no | no | Same as #25 (`PureMicroPassesGeneral.ml:1734–1914`). |
| 35 | 178 | `simplify_aggregates_unchanged_fields` | yes | no | no | no | no | Drops no-op struct field updates `{ x with f := x.f }` (`PureMicroPassesGeneral.ml:2032–2216`). |
| 36 | 183 | `merge_identical_match_branches` | yes | no | no | no | no | Collapses match branches with identical normalized expressions into `_ => e` (or drops the `Switch` if all branches are identical, `PureMicroPassesGeneral.ml:2240–2325`); same binds on every dynamic path. |
| 37 | 185 | `simplify_lambdas (pass 2)` | yes | no | no | no | no | Same as #9 (`PureMicroPassesGeneral.ml:404–445`). |
| 38 | 188 | `simplify_let_bindings (pass 2)` | yes | no | yes (`ok`, dead after `fail`) | no | no | Same as #10 (`PureMicroPassesGeneral.ml:602–697`). |
| 39 | 191 | `inline_useless_var_assignments (pass 4)` | yes | no | no | no | no | Same as #11 (`inline_pure=false`; `PureMicroPassesGeneral.ml:848–1013`). |
| 40 | 196 | `filter_useless (pass 2)` | yes | no | yes (narrow) | no | no | Same as #17 (`PureMicroPassesGeneral.ml:1140–1310`, `PureUtils.ml:1560–1627`). |
| 41 | 200 | `simplify_let_then_ok (pass 2)` | yes | no | yes (bind wrapper) | no | no | Same as #19 (`ignore_loops=false`; `PureMicroPassesGeneral.ml:1650–1717`). |
| 42 | 204 | `simplify_binop_panic_then_wrapping` | yes | no | no | yes (built-in binop) | no | Merges `let _ ← (x op_panic y); let p := (x op_wrap y)` into `let p ← (x op_panic y)` for built-in `Add/Sub/Mul/Div/Rem` on `FVar`s (`PureMicroPassesGeneral.ml:464–550`). |
| 43 | 208 | `recover_builtin_index_functions` | yes | no | no | no | no | 1-to-1 rewrites 4 stdlib `Index`/`IndexMut` array/slice calls to `Pure (IndexAtIndex / IndexMutAtIndex)` (`PureMicroPassesGeneral.ml:2885–2943`). |
| 44 | 209 | `filter_useless (after index recovery)` | yes | no | yes (narrow) | no | no | Same as #17; now catches built-in shared-then-shared/mut index pairs recovered by #43 (`PureUtils.ml:1607–1627`). |
| 45 | 211 | `simplify_lambdas (after index recovery)` | yes | no | no | no | no | Same as #9 (`PureMicroPassesGeneral.ml:404–445`). |
| 46 | 213 | `inline_useless_var_assignments (after index recovery)` | yes | no | no | no | no | Same as #11 (`inline_pure=false`; `PureMicroPassesGeneral.ml:848–1013`). |
| 47 | 219 | `simplify_array_slice_update` | yes | no | yes (`index_mut`+`back`→`update`) | yes (`index_mut`+`back`→`update`) | yes (built-in `update`) | Matches built-in `let (_, back) ← index_mut a i` (ignored read `_`, single use of `back`) + `back v` (`PureMicroPassesGeneral.ml:2978–3184`, `L3043–3121,3150–3180`), replacing them with `let a' ← update a i v` after the last free var of `v`. Never drops or merges user/opaque calls (see census below). |
| 48 | 223 | `simplify_let_then_ok (pass 3)` | yes | no | yes (bind wrapper) | no | no | Same as #19 (`ignore_loops=false`; `PureMicroPassesGeneral.ml:1650–1717`). |
| 49 | 227 | `decompose_monadic_let_bindings` | no (`Config.ml:286`) | no | no | no | no | Disabled for Lean (Coq only; `PureMicroPassesGeneral.ml:3258–3281,3306–3307`). |
| 50 | 231 | `decompose_nested_let_patterns` | no (`Config.ml:301`) | no | no | no | no | Disabled for Lean (Coq only; `PureMicroPassesGeneral.ml:3225–3252,3282–3293,3312–3313`). |
| 51 | 235 | `unfold_monadic_let_bindings` | no (`Config.ml:315`) | no | no | no | no | Disabled for Lean (`PureMicroPassesGeneral.ml:3368–3419`). |
| 52 | 240 | `lift_pure_function_calls` | yes (`Main.ml:552`) | yes (`toResult` lift) | no | no | no | Promotes pure `let pat := op ...` (in monadic context, for `lift_unop`/`lift_binop`/`lift_fun`, `L766–807`, without `TDynTrait`) into `let pat ← toResult (op ...)` (`PureMicroPassesGeneral.ml:3434–3514`, L3495–3505). |
| 53 | 243 | `update_match_over_isize_usize` | yes | no | no | no | no | Rewrites `match x` over `isize`/`usize` to `match x.val` over `Int`/`Nat` (`PureMicroPassesGeneral.ml:4087–4140`). |
| 54 | 397 | `decompose_loops` *(post-list)* | yes | no | no | no | no | Extracts `Loop` nodes into auxiliary loop functions (`PureMicroPassesLoops.ml:2964–3281`). |
| 55 | 413 | `filter_loop_useless_inputs` *(post-list)* | yes | no | no | no | no | Drops constant/unused loop parameters (`PureMicroPassesLoops.ml:3331–3445`). |
| 56 | 430 | `decompose_loop_bodies` *(post-list)* | yes | no | no | no | no | Factors loop body continuations into auxiliary `_body` functions (`PureMicroPassesLoops.ml:3448–3717`). |
| 57 | 444 | `loops_to_fixed_points` *(post-list)* | yes | no | no | no | no | Lowers non-recursive `Loop` nodes to `LoopOp` fixed-point calls (`PureMicroPassesLoops.ml:3283–3329`). |
| 58 | 464 | `simplify_let_then_ok (final pass)` *(post-list)* | yes | no | yes (bind wrapper) | no | no | Same as #19 (`PureMicroPassesGeneral.ml:1650–1717`). |
| 59 | 489 | `intro_massert (post-loop pass)` *(post-list)* | yes | yes (`massert`) | no | no | yes (`massert` only) | Same as #6 on post-loop `Result.Fail` branches (`PureMicroPassesGeneral.ml:30–163`). |
| 60 | 518 | `add_fuel` *(post-list)* | no (`use_fuel=false`) | no | no | no | no | Disabled for Lean (`Config.ml:217`, `Main.ml:544`; `PureMicroPassesGeneral.ml:3521–3729`). |
| 61 | 597 | `add_type_annotations` *(post-list)* | yes | no | no | no | no | Wraps ambiguous expressions in `Meta (TypeAnnot, e)` (`PureMicroPassesAnnots.ml:11–457`). |
| 62 | 601 | `compute_reducible` *(post-list)* | yes | no | no | no | no | Sets `backend_attributes.reducible = true` on thin loop-forwarding functions (`PureMicroPasses.ml:289–309`). |

**Census for pass #47 (`simplify_array_slice_update`):** An instrumented run over the pinned `kernel-whole.llbc` (2,480 transparent functions) recorded 26 firings: 23 with 0 intervening monadic binds and 3 with at least one intervening bind (`flat::read_directory` ×2 over built-in `@arrayUpdate usize 17usize`, and `nbe::Engine::collect_values_slice` ×1 over pure `Vec::index` on `EnvNode`). Zero sites reorder across any host/state-dependent external, allocation, or opaque call.

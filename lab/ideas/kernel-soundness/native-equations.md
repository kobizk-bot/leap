# Native arithmetic by checked equations

`leap-kernel` accelerates fourteen binary `Nat` operations (`add`, `sub`, `mul`, `pow`, `div`, `mod`, `gcd`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`) on numerals using big integers (`kernel/src/native.rs`).

An operation runs natively only after its installed definition satisfies a finite set of equation schemas. From those schemas, $\mathrm{op}\,(N\,a)\,(N\,b) \equiv N\,(f\,a\,b)$ (or the corresponding `Bool` literal of $f\,a\,b$) follows for all numerals by induction in the metatheory (`verified_eq` and `native_row_sound` in `theory/Model/Native/Ops.lean`), matching metalean's verified accelerations (`Checker/Fast/Acceleration/`) targeting Lean 4.35 definitions.

## Schemas

Each schema is static first-order data specifying either an equation $\Gamma \vdash \mathrm{lhs} \equiv \mathrm{rhs} : T$ or a typing $\Gamma \vdash e : T$. Rust verifies each schema on closed terms using the kernel's own inference and conversion: check that $\Pi \Gamma,\, T$ is a type, check $\lambda \Gamma.\, \mathrm{lhs}$ and $\lambda \Gamma.\, \mathrm{rhs}$ against $\Pi \Gamma,\, T$, and check that the two lambdas convert.

A single generic lemma recovers an open metalean `Rule Γ lhs rhs T` from that check by inverting the $\Pi$ typing (`pi_isType_inv`), weakening, applying both lambdas to the context variables, and $\beta$-reducing (requiring neither $\eta$ nor $\Pi$-extensionality).

| Family | Operations | Verified equations |
| --- | --- | --- |
| **Primitive recursion** | `add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft` | Base and successor equations on the second argument (both for `beq`, `ble`), with `sub` via `pred`, `mul` over `add`, `pow`/`shiftLeft` over `mul` (as in metalean's `AccelVerify`) |
| **Right shift** | `shiftRight` | `x >>> 0 ≡ x` and `x >>> succ y ≡ (x >>> y) / 2` over `div` |
| **Fuel recursion** | `div`, `mod` | `Nat.div.go`, `Nat.modCore.go`, and `mod`'s wrapper: `1 ≤ y` entry via `Nat.decLe` starting `go y hy (succ x) x (Nat.lt_succ_self x)`; each step tests `y ≤ x` and recurs on `x - y` with typed `Nat.div_rec_fuel_lemma x y fuel hy hle h`, building on `sub` and `ble` |
| **`WellFounded.Nat.fix`** | `gcd` | Functional `G` from the body, `fix.go` unfolding with typed `WellFounded.Nat.fix._proof_1 … : μ y < k`, `eager`, and `gcd`'s zero test and recursive call on `⟨n % m, m⟩` with its private `_proof_1`, building on `mod` and `beq` |
| **`WellFounded.Nat.fix`** | `land`, `lor`, `xor` (via `Nat.bitwise`) | Functional `G` and `fix.go` unfolding as above, plus `Nat.bitwise`'s zero tests, halving call with its private `_proof_1`, low-bit test, and four truth-table schemas, building on `mod`, `beq`, `div`, and `add` |
| **Decidability** | `Decidable`, `Bool.Reflects`, `dite`, `Nat.decLe`, `instDecidableEqNat`, `instDecidableEqBool` | `dite` reduction on `Decidable.intro` in both branches and unfolding of decidability instances to `ble`, `beq`, and literal comparison |

## Helpers and witnesses

Besides the operation and builtins (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`), schemas resolve helper constants from the operation's definition closure (reachable through definition values, never theorem bodies). Constants are indexed by spelling with copy suffixes (`._leap_copy.k`) and private prefixes stripped, failing closed on missing or ambiguous spellings.

Spellings act only as hints: soundness rests entirely on the checked schemas, so a helper with the right name but wrong definition simply fails verification.

Proof terms used in definitions (`Nat.div_rec_fuel_lemma`, `fix._proof_1`, private `_proof_1` helpers) are extracted directly from the body rather than assuming library lemmas like `Nat.mod_lt`. `Bool` is inferred from `Bool.true` and required only by operations that mention it, so roots without `Bool` still accelerate `add`, `sub`, `mul`, `pow`, and `shiftLeft`.

## Breaking circularity

Schema checks run on a fresh engine with native arithmetic disabled, a fresh store, and fixed heartbeat and recursion budgets independent of the caller's limits. Schemas mention only variables and the literals `0`, `1`, and `2`, and operation dependencies (such as `mul` on `add`) form an acyclic order.

An evaluator never runs schema checks directly. Instead:

- When a declaration check or a `Kernel.whnf` / `isDefEq` / `check` query hits an unverified operation, it stops via its budget and records the wanted operation.
- Its owner (`check_declaration`, `Input::query`) verifies the operation's schemas on a separate engine and replays the check from the start.
- Inductive checks record verdicts once up front before installing provisional rows, keeping those verdicts in later stages only under an identical resolution of engine-known names. Quotient checks use no native operations.

## Caching

Verdicts are cached per operation name together with the exact resolution of every engine-known name (`nbe::Known`) used during verification, and are dropped whenever a store runs under a different resolution.

Because the environment grows monotonically (rollback drops all stores, and partial-axiom masks swap only partial definitions that checks never unfold), verdicts carry across context generations with matching resolutions, survive store value flushes at module boundaries, and persist in frozen bases (`snapshot::freeze`) for the lifetime of thawed inputs. Exhausting the fixed schema-check budget produces a deterministic negative verdict, never a transient error.

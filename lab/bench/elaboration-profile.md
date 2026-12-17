# Elaboration profile

Where Lean 4.35's CPU time goes when it elaborates Mathlib files, split finely enough to bound what a faster stack can gain while keeping Lean's metaprogramming API (`Expr`, `MetaM` and their behavior), on which Mathlib's tactics depend. Scripts and data are in [elaboration-profile/](elaboration-profile).

## Method

The 16 files of the [`check` benchmark](../../bench/mathlib-slices.md), each re-elaborated with Mathlib's lakefile options ([mathlib-options](elaboration-profile/mathlib-options)) under `perf record -e cycles:u --call-graph dwarf` at 499 Hz ([record.sh](elaboration-profile/record.sh)). Stock Lean has no frame pointers, so stacks are unwound from DWARF and deep ones are truncated. [classify.py](elaboration-profile/classify.py) credits each sample to the innermost meaningful component on its stack: runtime functions, containers, `Expr`/`Name`/`Level` helpers and monad plumbing pass their cost to their caller, and any sample under import counts as import. Truncation does not affect this attribution. Inclusive shares, which need the whole stack, are lower bounds. The interpreter and kernel shares agree with Lean's own profiler within a few points. `cycles:u` excludes system time, which import spends on page faults, so the import share is a lower bound too.

## Result

| component | share of CPU | share excluding import |
| --- | ---: | ---: |
| import | 19% | |
| term core: `isDefEq`, `whnf`, `inferType`, `instantiateMVars`, substitution and universe instantiation | 28% | 34% |
| interpreter running Mathlib's metaprograms, including Mathlib's linters | 14% | 17% |
| environment and name lookups: reducibility status, attributes, extension state, name resolution | 8% | 10% |
| other `Meta` bookkeeping: metavariable declarations, telescopes | 7% | 9% |
| kernel | 4% | 5% |
| the rest: instance-search and `simp` logic, discrimination trees, term and command elaboration, compilation, parsing, linting | 20% | 25% |

Counted inclusively, the term core sits under at least 47% of non-import time and instance search under at least 32%. By leaf frame, reference counting and allocation are 27% of non-import time, hash maps and tries 9%, and C++ `Expr` primitives (instantiate, abstract, equality) 6%. Within the term core, reference counting and allocation are 30% and the C++ primitives 11%.

## Reading

Under API compatibility, the components split into those a new stack can replace below the API (import, interpretation, kernel, term core, bookkeeping and lookups: about 80% of CPU) and the logic that stays as it is (20%). Replacing the runtime alone (no import, metaprograms compiled about 4 times faster, a fast kernel) leaves 67% of CPU, a 1.5× speedup. Making the term core 10 times faster and bookkeeping and lookups 3 times faster on top leaves 32%, about 3×. With everything but the remaining logic free, the ceiling is 5×. Larger gains under the same API have to come from doing less work rather than doing it faster, for example by reusing instance-search results across files and builds, which the API cannot observe if the answers are the same.

## Verification code

The same classification on five software-verification projects, 16 random built files each ([projects.sh](elaboration-profile/projects.sh)): CompPoly (computable polynomial operations over finite fields), CompStark (STARK provers and verifiers), clean (zk circuits in a Lean DSL), evm-asm (a verified macro assembler for the zkEVM) and the Lean examples of Aeneas (Rust programs translated to Lean, with proofs). Shares are of non-import CPU; inclusive shares count every sample with such a frame on its stack and are lower bounds.

| | import (of all CPU) | term core | term core, inclusive | instance search, inclusive | `simp`, inclusive | kernel | interpretation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib (`check` files) | 19% | 34% | 47% | 32% | 23% | 5% | 17% |
| CompPoly | 26% | 42% | 62% | 19% | 12% | 9% | 7% |
| CompStark | 29% | 41% | 52% | 8% | 9% | 8% | 6% |
| clean | 14% | 36% | 46% | 19% | 40% | 10% | 9% |
| evm-asm | 33% | 27% | 45% | 14% | 21% | 22% | 10% |
| Aeneas examples | 15% | 47% | 63% | 15% | 69% | 2% | 4% |

On verification code instance search sits under 8 to 19% of non-import time, against at least 32% on Mathlib, while the term core takes the same or a larger share: unification, reduction, type inference, metavariable instantiation, and substitution and universe instantiation (7 to 20% alone). Much of it runs under `simp`, which covers 40% of clean's time and 69% of the Aeneas examples'. A core built for conversion and substitution therefore matters more for verification than for Mathlib, where instance search dominates.


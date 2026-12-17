# smalltt

## What it is

[AndrasKovacs/smalltt](https://github.com/AndrasKovacs/smalltt), by András Kovács: a small dependently typed language (type-in-type, Π types, Agda-style implicit arguments, pattern unification, top-level and local definitions) built as a demonstration of techniques for fast elaboration, about 3,000 lines of GHC Haskell plus benchmarks against Agda, Coq, Lean and Idris 2. The techniques, from its README and source (`src/CoreTypes.hs`, `src/Evaluation.hs`, `src/Unification.hs`):

- **Elaboration with normalization by evaluation.** Core terms are evaluated to values with closures and neutral spines, and read back ("quoted") only when a term must be stored. There is no substitution operation anywhere; the README contrasts this with Lean's substitution-based kernel, which needs memoization and free-variable annotations to be fast.
- **Glued evaluation.** A top-level constant applied to arguments evaluates to `VUnfold head spine ~value`: the unreduced application together with a lazily computed unfolding. Conversion checking uses the unfolding; quotation, metavariable solutions and error messages use the small unreduced form. One evaluator serves all purposes.
- **Paired values.** The elaborator carries types as pairs of a least-reduced and a more-reduced value (`data G = G {g1, g2 :: ~Val}`), so forcing a type to find a Π does not throw away the small form or repeat the work later.
- **Bounded speculation in unification.** Three modes: *rigid* (the start: solve metavariables; on equal top-level heads, try the spines once in flex mode, else unfold and continue in full mode), *flex* (no unfolding, no meta solutions) and *full* (always unfold). Unification backtracks at most once on any path, and never solves a metavariable approximately (`f ?0 = f ?1` does not set `?0 := ?1`).
- **Small metavariable solutions.** Solutions are quoted without unfolding top-level definitions or solved metas, eta-short where possible, with scope and occurs conditions still checked up to full reduction (an `Irrelevant` placeholder stands for parts that reduce away).
- **Metavariable freezing.** Metas are solvable only within the top-level definition that created them, so the occurs check only looks into solutions of the current definition's metas, each visited at most once.
- **Laziness only where needed.** Definitions, Π instantiation and spines of top-level applications are lazy; other applications are call by value.
- **No pervasive hash-consing,** on the argument that it does not prevent the size explosions that come from β-reduction.
- **Engineering:** a large GHC allocation area (`-A64M`), custom exceptions, a custom hash table, and a fast parser (`flatparse`, 2 to 3 million lines per second).

## Claims

From the README, measured in 2021 on an Intel 1165G7 laptop against Lean 4.0.0 nightly 2021-11-20, Agda 2.6.2, Coq 8.13.2 and Idris 2:

- Elaboration of `stlc10k` (Church-encoded simply typed λ-calculus, 10k lines, heavy in implicit arguments and metas) in 0.31 s, against 13.0 s for Lean, 16.2 s for Agda and 130 s for Idris 2; a 1M-line variant (`stlcSmall1M`) in 8.7 s against 615 s for Lean.
- Constant time on the `idTest` and `pairTest` asymptotics benchmarks (iterated `id`, nested pairs whose types double in size), where all other systems time out; in Lean, elaboration of `pairTest` is linear and code generation exponential.
- Conversion of Church numerals of size 10M in 0.71 s, against 61 s in Lean; Lean shortcuts all the binary-tree conversion benchmarks in about 1 ms through more aggressive approximate conversion.

## Verified

Lean 4.35.0 on smalltt's own Lean benchmark files (`bench/`, at smalltt `ea99b0f`), `lean -Dprofiler=true`, on this shared 16-core host at a load average of about 7:

| file | wall | CPU | elaboration | code generation (LCNF + IR) | linting | parsing | pre-definitions | kernel |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `stlc` | 0.55 s | 0.55 s | 0.07 s | 0.06 s | 0.02 s | 0.01 s | 0.01 s | 0.01 s |
| `stlc5k` | 15.2 s | 19.8 s | 3.2 s | 3.1 s | 0.97 s | 0.42 s | 0.59 s | 0.80 s |
| `stlc_small10k` | 9.6 s | 16.6 s | 4.2 s | 3.1 s | 1.9 s | 0.84 s | 0.54 s | 0.59 s |
| `stlc10k` | 31.3 s | 40.9 s | 7.0 s | 5.9 s | 2.1 s | 1.3 s | 1.2 s | 1.2 s |

smalltt at the same revision, built with GHC 9.4.7 (`stack build`, no LLVM), on the same host and files' `.stt` versions, first load and then reload in its REPL: `stlc` 0.013 s, `stlc5k` 0.43 s then 0.19 s, `stlc_small10k` 0.21 s then 0.07 to 0.20 s, `stlc10k` 0.61 s then 0.40 s (68,000 metavariables, 3,120 definitions). On `stlc10k` that is 51 times faster than Lean's wall time, and 11 times faster than Lean's elaboration category alone.

Lean 4.35 takes longer on `stlc10k` than the README's 2021 nightly (31 s against 13 s, on a different and loaded machine). Code generation is about as large as elaboration: Lean compiles every definition, including Church-encoded types that are never run.

## Relevance

Goal 1. smalltt is the reference design for a fast elaborator core, and its techniques map onto the parts of Lean's elaborator that dominate builds: unification (`isDefEq`) and the elaborator's own reduction (`whnf`), on which typeclass inference, `simp` and tactics run, all written in Lean in `Lean.Meta` on substitution-based terms. leap's Rust kernel already uses NbE; glued values, paired values, bounded speculation and freezing are the additional pieces an elaborator needs.

What smalltt does not have is most of what Lean's elaborator does: typeclass resolution, tactics and their backtracking over saved states, universe levels, inductive types, recursion compilation and code generation. Mathlib's tactics are Lean programs that call `isDefEq`, `whnf` and `instantiateMVars` through the `MetaM` API and depend on their behavior, so a faster core must keep that API. The [hill-climbing gate](../../bench/mathlib-slices.md) compares types and definition bodies up to definitional equality, so a stack may adopt techniques that change the elaborated terms, such as smalltt's eta-short metavariable solutions or different unfolding choices; the remaining constraint is that downstream files, whose tactics match terms syntactically, still elaborate. Separately, Lean compiles every definition at elaboration time; deferring compilation until code is executed would save the code-generation share on files like these.

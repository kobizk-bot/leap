# CertiCoq, MetaCoq and verified Lean compilation

## What it is

The Coq/Rocq projects that verify the path from a dependently typed proof assistant's terms to machine code, and the state of the same for Lean.

- **MetaCoq** ([MetaRocq/metarocq](https://github.com/MetaRocq/metarocq), now MetaRocq): Coq's metatheory formalized in Coq, with a verified type checker and verified erasure of types and proofs to an untyped call-by-value calculus. Sozeau et al., "Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq", POPL 2020; Forster, Sozeau and Tabareau, "Verified Extraction from Coq to OCaml", PLDI 2024.
- **CertiCoq** ([CertiRocq/certirocq](https://github.com/CertiRocq/certirocq), now CertiRocq): a compiler from Gallina through MetaCoq's erasure and a micropass backend to CompCert's Clight, verified in Coq. Anand et al., "CertiCoq: A verified compiler for Coq", CoqPL 2017.

## Claims

- The pipeline from a Gallina term to Clight is verified, with CompCert taking it to assembly. The step that reifies the term from Coq's OCaml kernel into a Coq datatype is not verified ([MetaCoq overview](https://arxiv.org/abs/2107.07670)).
- Together, MetaCoq's verified checker, CertiCoq and CompCert would give an end-to-end verified implementation of Coq's kernel.

## Lean

There is no verified compiler for Lean. Lean's compiler erases proofs and types and lowers to an intermediate representation for C code generation; its new LCNF-based backend, including C emission from LCNF, was completed in Lean 4.30 ([release notes](https://lean-lang.org/doc/reference/latest/releases/v4.30.0/)). Formal work so far: [Lean4Lean](lean4lean.md) formalizes the type theory but not the compiler; [turbo-lean](turbo-lean.md)'s "verified" lowering is about an in-repo toy IR; an experimental LCNF resource model sits in a [lean4lean fork PR](https://github.com/DericHuynh/lean4lean/pull/1) and says itself that it is not a certified replacement for the compiler.

## Relevance

Goals 3 and 5. MetaCoq plus CertiCoq is the blueprint for "formal theory of Lean beyond kernels": a formal semantics of the source (Lean4Lean's theory plays MetaCoq's role), verified erasure, and a verified lowering to a target with its own verified compiler. The pieces Lean lacks are a semantics of LCNF and of the runtime (reference counting, `lean.h` objects, bignums), which is also what would let Lean drop `Lean.ofReduceBool` and `native_decide` from its trusted base.

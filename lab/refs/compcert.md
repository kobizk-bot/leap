# CompCert

## What it is

[CompCert](https://compcert.org), by Xavier Leroy and others, now sold by AbsInt: an optimizing C compiler whose translation from CompCert C abstract syntax to assembly abstract syntax is proved in Coq/Rocq to preserve semantics. Reference: X. Leroy, "Formal verification of a realistic compiler", CACM 52(7), 2009.

## Claims

From [compcert.org](https://compcert.org/compcert-C.html):

- Verified: the compiler core, from CompCert C ASTs to assembly ASTs. Not verified: the front end (C source to CompCert C ASTs), and the assembler and linker, for which the system's standard tools are used.
- Targets PowerPC, ARM, RISC-V and x86 (32 and 64 bit). Generated code is about 10% slower than GCC 4 at `-O1`, and about 90% of GCC `-O1` on ARMv8.

Monniaux and Boulmé catalogue the remaining trusted base in "The Trusted Computing Base of the CompCert Verified Compiler" ([arXiv 2201.10280](https://arxiv.org/abs/2201.10280)): the source and target language models, the unverified front end, assembler and linker, Coq's extraction and the OCaml compiler and runtime, and calls to external algorithms.

## Relevance

Goals 3 and 5: the reference point for what a verified compiler is and what it still trusts. A verified Lean compiler would face the same split: a verified middle, unverified edges (parsing on one side, assembling and linking on the other), and a trusted extraction or bootstrap path for the compiler itself. CakeML closes the last gap by bootstrapping inside the logic ([CakeML](cakeml.md)).

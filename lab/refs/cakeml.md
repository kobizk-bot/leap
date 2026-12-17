# CakeML and Candle

## What it is

[CakeML](https://cakeml.org): a verified implementation of a substantial subset of Standard ML, developed in HOL4. The compiler is verified end to end from source to machine code and bootstrapped inside the logic, so the verified compiler binary itself is produced by evaluating the verified compiler in HOL4. References: Kumar, Myreen, Norrish and Owens, "CakeML: a verified implementation of ML", POPL 2014; Tan, Myreen, Kumar, Fox, Owens and Norrish, "The verified CakeML compiler backend", [JFP 2019](https://www.cambridge.org/core/journals/journal-of-functional-programming/article/verified-cakeml-compiler-backend/E43ED3EA740D2DF970067F4E2BB9EF7D).

Candle (Abrahamsson, Myreen, Kumar and Sewell, "Candle: A Verified Implementation of HOL Light", [ITP 2022](https://drops.dagstuhl.de/opus/volltexte/2022/16712), extended in JAR 2025) is a clone of HOL Light running on a verified CakeML read-eval-print loop, with a soundness theorem for the whole system down to the machine code; "Fast, verified computation for Candle" followed at ITP 2023.

## Claims

- Targets x86-64, ARMv6, ARMv8, MIPS-64 and RISC-V; the generated code includes a verified runtime with a generational copying garbage collector and verified bignum arithmetic (JFP 2019).
- Candle's soundness theorem covers every theorem the running prover produces, down to the machine code that runs.

## Relevance

Goals 3 and 5. CakeML is the existence proof for the "e2e formalized compiler" end of goal 5: compiler correctness, a verified runtime (GC and bignums, the parts [con-leche](con-leche.md) still trusts in Lean) and in-logic bootstrapping that removes the trusted extraction step CompCert keeps. Candle shows the same for a prover: a verified LCF kernel running on a verified compiler. The Lean analogue would be a verified Lean checker compiled by a verified Lean compiler, which needs a formal semantics of Lean's compiled fragment ([CertiCoq](certicoq.md) is the closest prior work for a dependently typed source language).

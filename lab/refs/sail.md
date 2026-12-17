# Sail

## What it is

[rems-project/sail](https://github.com/rems-project/sail): a language for instruction set architecture semantics, from Cambridge and collaborators. One specification generates emulators, documentation, coverage tools, test generators and theorem-prover definitions for Isabelle, Rocq and Lean. Full ISA models exist for RISC-V ([riscv/sail-riscv](https://github.com/riscv/sail-riscv), the RISC-V International golden model), Armv8-A/Armv9-A (translated from Arm's own ASL), CHERI and others. Reference: Armstrong et al., "ISA Semantics for ARMv8-A, RISC-V, and CHERI-MIPS", POPL 2019.

## Claims

- The Lean backend is new: libsail 0.19 calls it "highly experimental" and says it will likely not compile all Sail programs ([changelog](https://ocaml.org/p/libsail/0.19/CHANGELOG.html)).
- sail-riscv generates a Lean model of RV64 and has an experimental emulator in Lean (`lean_emulator/`); a generated executable target avoids axioms and noncomputable definitions so it can be run (sail-riscv README and history).
- Theorem-prover output can target several monads, among them a sequential state monad with nondeterminism and exceptions (sail-riscv README).

## Relevance

Goal 3. Assembly-level verification in Lean needs a trusted ISA semantics, and Sail is where the authoritative ones are maintained; generating them into Lean avoids hand-written models that drift. Whether the generated RISC-V model is usable for proofs at scale (term size, elaboration time, how its monad reduces) is the open question, and a natural [`bench/`](../../bench) workload. [LNSym](lnsym.md) is the hand-written alternative for Arm.

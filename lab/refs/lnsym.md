# LNSym

## What it is

[leanprover/LNSym](https://github.com/leanprover/LNSym): a symbolic simulator for Armv8 machine code in Lean. It contains a Lean model of a subset of Armv8 with conformance testing against hardware, symbolic simulation tactics, and proofs about native code, among them SHA-512 and AES-GCM routines (`Proofs/SHA512`, `Proofs/AES-GCM`), plus ELF test inputs from AWS-LC.

## Claims

- The ISA model is checked by conformance tests against real Aarch64 hardware (run by `make` on Aarch64 machines).
- The proofs are about the machine code of cryptographic routines, not their source.

## Relevance

Goal 3: the Lean precedent for proofs about assembly, and a workload where elaboration and kernel cost come from symbolic simulation of long instruction sequences, a different shape from Mathlib. Worth a [`bench/`](../../bench) entry. turbo-lean's `LNSym`-named ARM64 model is an unrelated in-repo stand-in.

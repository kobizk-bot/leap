# References

One page per paper, project or system, named `<short-name>.md`. Each page has:

- **What it is**: one paragraph, with links.
- **Claims**: what the authors say, quoted or closely paraphrased, with numbers.
- **Verified**: what we checked ourselves and how. A claim nobody here has checked stays under Claims.
- **Relevance**: which leap goals it touches and which ideas it feeds.

## Index

- [dean](dean.md): content-addressed caching and citation for Lean kernel checking
- [turbo-lean](turbo-lean.md): incremental verification and native compilation tooling for Lean 4
- [zklean](zklean.md): succinct zk certificates for Lean claims
- [EasyProver](easyprover.md): agentic Lean proving with an elastic elaboration service (arXiv 2610.38174)
- [Lean Kernel Arena](lean-kernel-arena.md): benchmark of independent Lean kernels; nano-lean, sokonanoda, nanoda and our own checkers
- [Lean4Lean](lean4lean.md): a Lean kernel in Lean with a formalized metatheory
- [con-leche and con-ron](con-leche.md): Lean checkers with a machine-checked consistency proof, in Lean and in Rust via Aeneas
- [Metamath Zero](metamath-zero.md): explicit-derivation proofs checked in milliseconds, aiming at a verifier verified to the binary
- [CompCert](compcert.md): verified optimizing C compiler and its remaining trusted base
- [CakeML and Candle](cakeml.md): verified ML compiler bootstrapped in logic, and HOL Light verified down to machine code
- [CertiCoq, MetaCoq and verified Lean compilation](certicoq.md): verified checking, erasure and compilation for Coq; the state of the same for Lean
- [Aeneas](aeneas.md): Rust verification by translation to Lean
- [Sail](sail.md): ISA specification language with a Lean backend, source of the RISC-V golden model
- [LNSym](lnsym.md): Armv8 machine-code symbolic simulator in Lean
- [zkPi](zkpi.md): zkSNARK for Lean typing derivations (CCS 2024)
- [Ix](ix.md): content-addressed Lean environments and zk proofs of type checking
- [Lean's build pipeline](lean-build-pipeline.md): Lake, caches, module system, parallel and incremental elaboration, `lake check`
- [The `.olean` format](olean.md): Lean's compiled-module files, a memory image mapped at import; module-system split into exported, server and private parts
- [smalltt](smalltt.md): fast dependently typed elaboration by NbE, glued evaluation and bounded speculative unification

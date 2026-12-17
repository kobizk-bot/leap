# Ix

## What it is

[argumentcomputer/ix](https://github.com/argumentcomputer/ix), by Argument Computer (formerly Lurk Lab): "a zero-knowledge proof-carrying code platform" for Lean 4. Its predecessor [Yatima](https://github.com/argumentcomputer/yatima) compiled Lean to the Lurk language for recursive SNARKs and introduced nameless content addressing of Lean expressions, declarations and environments. Ix components, from its README:

- a compiler from Lean environments to **ixon**, an alpha-invariant, content-addressed serialization, with a decompiler that restores names and other metadata kept in separate objects;
- **Aiur**, a first-order functional zkDSL that generates multi-STARK circuits, with optional CUDA proving;
- the **IxVM**, which reduces and type-checks ixon inside the proof system (not yet released);
- a **certified ixon checker** (`IxC/Kernel`) derived from [con-leche](con-leche.md), proved to accept only environments with a set-theoretic model, on the standard axioms;
- sharing of ixon data over the iroh peer-to-peer network.

The repository says it is pre-alpha and not to be used for any purpose.

## Claims

From the README and `docs/`:

- Goal: verify type checking of any Lean program, Mathlib included, against a certificate of about 1 KB in under 100 ms.
- Compiling Mathlib (736,624 constants) to ixon takes 63.6 s in Rust (723 s in the Lean reference implementation), giving a 3.16 GB file; the Lean and Rust compilers produce byte-identical output (`BENCHMARKS.md`).
- The final Groth16 wrap of an Init proof takes 7.35 s on CPU and 2.61 s with CUDA, for a 196-byte proof (`docs/proof-benchmark-comparison.md`). Design documents describe proving Init in 21 shards and Mathlib in about 239.
- Its kernel's consistency proof does not cover the compiler, the Rust kernel or the IxVM (`docs/kernel.md`).

## Relevance

Goals 1 and 2, and the closest existing system to the [content-addressed store](../ideas/content-addressed-store.md): alpha-invariant content addresses for every Lean declaration, a checker with a consistency proof, sharded zk proving of environment checking, and peer-to-peer distribution of addressed data. Its address scheme is a third one to compare with dean's addresses and zklean's identities. Whether its sharded proofs of Init reach Mathlib, and at what cost, is the measurement to watch.

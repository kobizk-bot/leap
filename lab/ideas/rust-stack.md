# A Lean stack in Rust

## Goals

1 (fast building and checking), 2 (zk), 4 (tooling), 5 (formal theory of Lean).

## Sketch

A new elaborator for Lean's surface language, written in Rust around one engine that it shares with [leap-kernel](../../kernel/README.md). Time-critical work runs natively in the engine; metaprogramming stays in Lean, as a slower path that calls into the engine.

### Why a new elaborator

Swapping Lean's C++ layer (runtime, kernel, interpreter) while keeping the elaborator's Lean code and its metaprogramming API is bounded: on Mathlib files, an API-compatible stack gains about 3×, at most 5×, unless it does less work ([elaboration profile](../bench/elaboration-profile.md)). The larger gains, smalltt's 11 to 50× on elaboration-heavy code ([smalltt](../refs/smalltt.md)), need a different term representation and different algorithms inside unification and reduction, which Lean's `Expr` and `MetaM` fix. Forking Lean's elaborator in Lean itself would pay the same porting cost and stay limited by Lean's runtime, where reference counting and allocation take 27% of elaboration time.

### Why Rust

- The kernel is already Rust, and its normalization-by-evaluation engine is the starting point for the elaborator's.
- The kernel is being translated into Lean with an extended Aeneas for its correctness proof; the rest of a Rust stack can be verified the same way.
- Rust compiles to RISC-V, so the kernel and checker run inside zkVMs such as SP1 and RISC Zero without a port.
- Control over memory layout, allocation and parallelism, which Lean's runtime does not give.

### The engine (fast path, Rust)

- Hash-consed terms in a shared store, evaluated by normalization by evaluation with glued values (a constant application kept together with its lazy unfolding), as in smalltt.
- Unification with bounded speculation, `whnf`, type inference and metavariable instantiation.
- Instance search, with results cached across files and builds.
- `simp`: the rewriting loop, the lemma index and congruence.
- Decision procedures: `omega`, `ring`, `linarith` and the core of `norm_num`.
- The kernel, the [content-addressed declaration store](content-addressed-store.md), and an incremental query engine at declaration granularity, in the style of rust-analyzer's `salsa`, in a long-running process instead of one process per file.

On Mathlib files the term core alone is 28% of CPU and sits under at least 47% of non-import time, and instance search under at least 32% ([elaboration profile](../bench/elaboration-profile.md)).

### Metaprogramming (slow path, Lean)

Tactics, term and command elaborators, macros, notations, linters and commands are written in Lean against a meta API and call into the engine. Today this layer costs about 14% of Mathlib's CPU, mostly because it is interpreted; compiled, with fast engine calls underneath, it is a small share.

Extensions that are data, such as `@[simp]` lemmas, instances and attributes, stay on the fast path. Extensions that are code, such as simprocs, `norm_num` and `positivity` extensions and unification hints, become Lean callbacks that the engine invokes: slower per call, but rare.

`Expr` is handled the way Lean handles `Nat`, an inductive type in the logic with a different runtime representation. To Lean code it remains the inductive type with `.app f a` and `.const n us`; at runtime it is a handle into the engine's term store. A handle carries its constructor tag, the fields Lean code has read and its `Expr.data`, so compiled code matches on handles, reads their fields and builds applications over them (computing the new node's `data` as Lean does) without calling the engine; only a field's first read and the engine's own operations (`instantiate`, `whnf`, `isDefEq`) cross. A term Lean code builds is an ordinary Lean object until it reaches the engine, which then takes it into its store. Terms are not laid out as Lean objects: the store keeps its hash-consed layout, and a handle costs a few words. Metavariables, local contexts and the environment live in the engine and are reached through the functions Lean code already uses (`MVarId.assign`, `getLocalDecl`, `isDefEq`). The slow path can therefore be Lean's own `MetaM` API implemented on the engine, so that Mathlib's tactics run from source with no conversion at the boundary. What can still differ is behavior: changing one unification heuristic breaks 13 of 96 Mathlib files ([elaborator sensitivity](../bench/elaborator-sensitivity.md)), so compatibility is a list of fixes rather than a rewrite.

Meta code is Lean code, so the elaborator also handles Lean as a programming language (`do` notation, structures, typeclasses, `match`), which the mathematics needs anyway.

The split between the two paths follows where algorithms change: the engine is Rust where a different algorithm, cache or memory layout pays (unification, `whnf`, instance search, `simp`'s core, discrimination trees, `grind`'s core loops); the rest of Lean core and all packages' Lean code run as stock's Lean, compiled by the stack. The line moves only when a profile says a rewrite pays.

### Compiler

Lean code, from Lean core to a project's own definitions, is compiled by stock's compiler run as Lean code on the stack: definitions to LCNF to IR (λRC: boxing, borrowed parameters, explicit reference counting). The IR is the contract between the compiler and everything that runs code. Lean code is inlined at the LCNF level only, so a module's native code depends only on its own IR and the runtime and is cached by content. If LCNF is ever replaced, the replacement is written in Lean or in Aeneas-friendly Rust. The compiler will be patched for vector types and flat scalar arrays (SIMD, accelerators), so the stack builds the compiler's own modules rather than taking their `.ir` from stock.

IR has three consumers:

- LLVM, lowered directly from IR, ahead of time. LLVM inlines only the runtime's fast paths.
- The interpreter, a permanent tier: it runs inside a zkVM and is the reference the backends are tested against. Cranelift is an option for compiling code just in time.
- A small verified backend, used only where a computation's result enters the logic.

### Runtime and externs

The runtime is Rust, with the stack's own object layout; there is no `lean.h` ABI compatibility. Third-party C code builds against the stack's own header, source-compatible with `lean.h`.

Reference counting is correct by construction. Rust code holds Lean objects only through two handle types: an owned object, which releases its reference when dropped and takes another only by an explicit clone, and a borrowed object tied to a lifetime, which can be neither released nor kept past it. Raw object pointers exist only inside the object layer. Primitives, overrides and the compiled code's calls into the host declare their parameters and results in these types, and registration checks each signature against the IR's borrow annotations of the declaration it implements, so an owned/borrowed mismatch is a compile or registration error. Compiled code takes its increments and decrements from the IR alone. The reference-count checker is a test of the runtime, not its protection.

Every extern is in one table: symbol, Lean model, implementation, status. A compiled program reports the unverified externs it reaches, and a high-assurance mode rejects them. The goal is verified externs, written in a low-level layer of the stack's own pipeline, with refinement against the Lean model as the proof obligation.

The runtime and the native elaborator call each other, and neither is reachable through a second mutable path while one is in use. Native code enters the runtime through an entry that borrows the elaborator for its lifetime and publishes it to the runtime's primitives; a primitive reaches the elaborator through its own runtime, which it lends to the native code it calls, so native code that enters again gets the runtime the primitive waits on. Entering a runtime that is in use and not lent fails instead of aliasing it.

### Trust

leap-kernel is the only trusted component. It checks each declaration once, out of process and in the background while elaboration continues; any Lean Kernel Arena checker can check the same export. The elaborator, compiled tactics and the LLVM backend produce terms the kernel checks, so they are untrusted.

`native_decide` and `bv_decide` call `Lean.Meta.nativeEqTrue`, which compiles a Boolean computation, runs it and, when it returns `true`, adds an axiom `e = true`. A kernel cannot validate these axioms by reduction: their statements reach `partial` definitions (the LRAT certificate parser) and `System.Platform.numBits` (through `USize`, under `HashMap`), which the kernel cannot unfold, so stock's kernel and leap-kernel both get stuck on all six in Aeneas. On the stack the computation runs on the verified backend and verified externs, so the axiom rests on verified code.

### Compatibility with stock

A module built on the stack is compatible with stock's build of it when names users can write in source, and all types, match stock's exactly; definition bodies match up to the renaming of auxiliary declarations; theorem proofs are anything the kernel accepts. The gates and the file-build board check this contract and nothing beyond it.

### Artifacts, build and editing

The stack writes its own artifact format, content-addressed and memory-mapped, and no `.olean` files ([module artifacts](module-artifacts.md)); a dependency stock built enters as an artifact made from stock's export of it. The build system (declaration-level, parallel, incremental) and the language server (per-command snapshots, info trees) are part of the stack.

### Mathlib

The stack imports Mathlib's elaborated results rather than re-elaborating its source: stock Lean exports the kernel terms and the data tactics depend on (simp sets, instances, notations, attributes), and leap-kernel checks the export. New code elaborates against all of Mathlib's mathematics from the start, and Mathlib's macros and notations run from its IR because they use only the small syntax API. Re-elaborating Mathlib itself on the new stack comes later, as the `MetaM` layer and behavioral fixes mature.

### Alternatives considered

- Re-hosting Lean's elaborator unchanged on a new runtime, kernel and backend: compatible, but bounded at about 3 to 5× per file. Its edit-loop gains come from the long-running process and the declaration store, which this design includes.
- Forking Lean's elaborator in Lean: porting cost without the speed.
- A core in Haskell or OCaml, smalltt's languages: the same design without the zkVM and Aeneas paths or the shared kernel.

## Builds on

[smalltt](../refs/smalltt.md), [leap-kernel](../../kernel/README.md), [Lean's build pipeline](../refs/lean-build-pipeline.md) (including what is not written in Lean), [the `.olean` format](../refs/olean.md), [content-addressed declaration store](content-addressed-store.md), [zk proofs of kernel checking](zk-kernel.md), [elaboration profile](../bench/elaboration-profile.md), [elaborator sensitivity](../bench/elaborator-sensitivity.md), [Mathlib slices](../../bench/mathlib-slices.md).

## Open questions

- How large is the `MetaM` surface the slow path must implement? Count the distinct `Lean.Meta`, `Lean.Elab` and `Lean.Core` functions referenced by Mathlib, Batteries and Aesop.
- How much of Lean's surface language does the first milestone need: a term-mode elaborator with typeclass resolution on the imported Mathlib environment, checked by leap-kernel? Elaborate CompPoly's or ArkLib's term-mode declarations and record what fails.
- What does the export of Mathlib's elaborated environment need beyond lean4export's kernel terms: which environment extensions do tactics read, and in what form?
- Does smalltt's speedup survive typeclass-heavy mathematics, where much of the time is search rather than conversion? Compare instruction counts on the same declarations once the first milestone runs.
- How should the hill-climbing benchmarks change for a stack that does not re-elaborate Mathlib's source? New files on top of Mathlib, such as CompPoly's or ArkLib's, measured in instructions and in edit-loop cost.

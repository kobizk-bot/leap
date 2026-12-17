# The `.olean` format

## What it is

The file in which Lean stores a compiled module, so that importers can load the module's declarations and environment state without elaborating its source again. It is a memory image: Lean writes the module's in-memory objects (expressions, names, declarations, extension entries) into one contiguous region with internal pointers, and an importer `mmap`s the file back so that those objects are usable in place, without parsing. Sources: Lean 4.35.0, `src/lean/Lean/Environment.lean` (`ModuleData`, `OLeanLevel`, `writeModule`, `finalizeImport`) and, in the [lean4 repository](https://github.com/leanprover/lean4/tree/v4.35.0/src), `src/library/module.cpp` (header, save, read) and `src/runtime/compact.cpp` (the compactor).

**Contents.** One `ModuleData` value: whether the module uses the module system, its imports, the names and `ConstantInfo`s of its declarations (types, definition values, proofs), auxiliary names from the code generator, and the exported entries of every persistent environment extension, which is where instances, simp lemmas, notation, attributes, docstrings and similar metadata live.

**Layout.** An 88-byte header: the magic `olean`, a format version (2), a flag for the bignum encoding, the Lean version string (`4.35.0`), the git hash of the Lean build (`eb6cafb7…`), and the address at which the file wants to be mapped. Then the compacted objects, in Lean's runtime object layout. Writing goes through a compactor that copies the object graph, rewrites pointers to that base address, and deduplicates structurally equal objects. The base address is derived from a hash of the module name, so files are deterministic and different modules ask for different address ranges.

**Loading.** The importer maps each file at its requested address (`mmap` with `MAP_FIXED_NOREPLACE` on Linux). If that address is free, the pointers are already correct and loading costs page faults only; otherwise Lean reads the file into memory and fixes every pointer. Then `finalizeImport` builds the environment: it inserts every constant of every imported module into hash maps and replays each extension's entries into its state (for example, building discrimination trees of simp lemmas and instances). This second step is per process and per import set, which is why each `lean` process pays about 1 s to import Mathlib-sized dependencies ([edit loop](../bench/edit-loop.md)).

**Module system split.** For files using `module`, one module produces three files written as one compaction, where later files reference objects of earlier ones instead of copying them: `.olean` (the exported interface: statements, exposed definitions, theorems as axioms), `.olean.server` (extension state that only the language server reads) and `.olean.private` (everything else, including proofs and unexposed definition bodies). A plain `import` loads `.olean`; `import all`, non-module files and the language server also load the others. Next to them Lake writes `.ir` (the compiled intermediate representation that the interpreter runs for metaprograms), `.ilean` (an index of declaration positions for the editor), `.c` (generated C, compiled only for native code), a `.hash` per artifact and a `.trace` with the build inputs.

**Compatibility.** A file is only accepted by the exact Lean build that wrote it: the header's version and git hash must match. It cannot be read by other tools without reimplementing Lean's object layout, which is why independent checkers read lean4export's NDJSON instead.

## Claims

The module system's split makes 64% of Mathlib's data private and cuts the memory of `import Mathlib` by 48% (Lean FRO, [April 2026](https://lean-lang.org/presentations/20260424_INRIA/)).

## Verified

On the built Mathlib at the v4.35.0 toolchain bump (8,673 modules): `.olean` 1.82 GB, `.olean.server` 0.11 GB, `.olean.private` 3.71 GB, `.ir` 0.24 GB, `.ilean` 0.29 GB. The private part is 66% of the module data, consistent with the FRO's figure. The header of `Mathlib/Algebra/Group/Basic.olean` reads `olean`, version 2, flags 1 (GMP), `4.35.0`, git hash `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. A one-line proof edit in CompPoly changed `.olean.private`, `.olean.server` and `.ilean` and left `.olean` byte-identical ([edit loop](../bench/edit-loop.md)).

## Relevance

Goals 1 and 4, for compatibility only. The format makes loading the bytes nearly free and leaves two costs: rebuilding the environment's hash maps and extension states in every process, and the file-granular invalidation that Lake keys on these files. It is an image of Lean's runtime objects tied to one exact Lean build, so leap does not build on it as its own storage of elaborated Lean; reading and writing `.olean` serves only to interoperate with stock Lean and existing caches. The alternative is a store of declarations by content address ([content-addressed store](../ideas/content-addressed-store.md)) with precomputed extension state, which would remove both costs.

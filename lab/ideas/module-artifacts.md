# Native module artifacts

## Goals

1 (fast building and checking), 2 (zk), 3 (scaling), 4 (tooling).

## Sketch

Every module the stack builds is stored as one artifact, written by the build and read by the elaborator and leap-kernel of every process that imports the module. It is the stack's only import format. Stock Lean's export of a module is read only to produce the artifact of a module the stack does not build (a stand-in, see below), never by an importer. The artifact is memory-mapped, position-independent and content-addressed, as [`.olean`](../refs/olean.md) files are mapped images, but it is laid out for the stack's own stores, not for Lean's runtime objects.

### The file

A header, a section directory and the sections. Sections start on 64-byte boundaries and the Lean entries region on a page boundary, so each can be used in place from the mapping.

- **Header.** The magic `leapmod`, the format version, the toolchain identity (the Lean version the stack implements and the artifacts' format: the hashes of the bytes each encoding writes for its fixtures, which the elaborator's tests check, so that a change keeping the bytes keeps the format), the module name, and the module's origin: built from source, or a stand-in. Then the manifest: the module's whole import closure in canonical order (Kahn's topological order, ties broken by module name), each entry the module name and its artifact hash, with each direct import's flags (`private`, `all`, `meta`).
- **Directory.** For each section, its kind, offset, length and BLAKE3 hash.
- **Address.** The artifact hash is BLAKE3 over the header and the directory. The directory includes each section's hash, so the artifact hash pins every byte, and through the manifest the artifacts of every import. Two artifacts with one hash are the same module output, built over the same imports.
- **Checking.** A store's artifacts are checked against their hashes where they enter it from elsewhere (a dependency set's write, a checkpoint's restore from another process's store), and readers take a store's files as named: a build maps its dependencies' sections and reads their headers without hashing them, and skips the manifest, which only a restore compares. The kernel checks its own section's hash when it imports one.

| section | written and read by | content | importing it |
| --- | --- | --- | --- |
| kernel | leap-kernel | the module's committed kernel delta (below) | one validating linear pass that replays the delta into the kernel's environment; no type checking |
| terms | elaborator | names, levels, literals, metadata maps and term nodes, with section-local row numbers; a reference into an import is (manifest slot, row); each row's structural hash | read in place (below) |
| constants | elaborator | the module's constants, each with its export form (as is, as an axiom, absent), recursion data (well-founded, structural, functional-induction equations), and the renaming of auxiliary declarations against stock's | indexed by name in place |
| data | elaborator | the native elaboration data: instances, simp lemmas, reducibility, attributes, notations, structure and class data, in binary records | replayed into the elaborator's indexes in each process, as stock's `finalizeImport` replays extension entries |
| entries | meta layer | a compacted region of Lean objects: the persistent-extension entries the engine keeps no records of, and the module's IR | mapped at its preferred address, relocated if it is taken |
| parser | elaborator | the module's parser, token and syntax entries | replayed into the parser tables |

**Determinism.** Rows are numbered by one traversal from the module's declarations in commit order. Maps are written sorted. Nothing in a section depends on a process: no lane's store numbering, times, paths or lane-global names. The same source, options and import artifacts give byte-identical artifacts, whichever lane built the module and whatever else that lane had loaded.

### The kernel section

leap-kernel writes it from its own state after it commits the module's transaction, and reads it back with its own code. Writer and reader are safe Rust over a `&[u8]`, in the style the [Aeneas translation](../../kernel/README.md) can model. Mapping files and computing BLAKE3 happen outside, in one narrow boundary that hands the kernel the section's bytes and its hash. The proved property is a round trip: importing a section gives the environment delta of the accepted run that wrote it.

- **Content.** A version and a provenance tag (a module built from source, or stock's declarations for a stand-in or bootstrap module), then a manifest: the direct imports in source order, repeats included, each by name and kernel section hash, which pins that section's own imports in turn; and the modules of the closure the section references, by name and section hash. Then counted, tagged little-endian tables of names, universes, terms and declaration blocks. Each block is one accepted submission: a declaration, an inductive package with its generated constructors and recursors, or a mutual block of unsafe or partial definitions. A block carries its flags and its identity data for typed redeclaration.
- **References.** A row reference is (manifest slot, row), with one reserved slot for the section itself. Structural name, universe and term edges point backward within the section. Constant and projection references and declaration metadata use declaration identity, (manifest slot, block row), plus the display name. `_leap_copy` names, which depend on what a process installed before, never appear. The importer mints them from display names in manifest order, so two processes that import one closure get the same names. Rows the writer's process shares with modules outside the closure are written into the section itself.
- **Validation on load.** One linear pass checks the manifest against the artifacts given, shapes, bounds, arities, and dependency scope. Each reference resolves to an import or an earlier row, and a block references itself only where an inductive package or a recursive unsafe or partial block can. The reader then rebuilds metadata with the kernel's own constructors and replays the delta into `Input` transactionally. After import, the kernel holds the same `Input` a typed run leaves, so the checker has one representation.
- **Trust.** Importing a section does not type-check it again. The end-to-end theorem has one premise for this: every imported section was written by the kernel after an accepted run of its module, over exactly the imports its manifest names. The provenance tag is part of the hashed content, so the premise tells modules built from source from stand-ins, which the theorem does not cover. Collision resistance of BLAKE3 is stated once, where a hash stands for content.

The kernel section is separate from the elaborator's terms. Kernel terms are nameless and carry no metadata, the kernel must be able to read its section without trusting elaborator code, and the elaborator's layout can change for speed without touching the proof.

### Content addresses of declarations

The kernel section also records each declaration block's address, as in the [content-addressed store](content-addressed-store.md). The address hashes the block's kind, universe parameters, types and values, with each constant reference replaced by the referenced block's address, and the toolchain identity. It does not depend on which module holds the block.

Importing a section replays its blocks over exactly its manifest's imports. Reusing a verdict across contexts is different: when a process is about to check a block whose address an accepted section already carries, it would install that block instead of checking it. Acceptance also depends on the install site: name freshness, visibility, reserved names and the builtin configuration. So such reuse needs three things. The address must cover the kernel ABI and the builtin configuration. The install must still run the checks other than typing. And the proof needs a locality lemma, that typing depends only on the addressed closure. With reuse, a rebuild after an edit would recheck only the blocks whose content, or whose dependencies' content, changed.

### Importing in the elaborator

The elaborator's term store is hash-consed. Structurally equal terms are one term, and code relies on it: term equality is identity. That needs one index over all the terms a process can reach. Node, name and constant bytes can be shared between processes; the index and the replayed indexes of elaboration data cannot. Two kinds of imports serve different parts of a build:

- **Closed dependency sets.** The dependencies a build does not rebuild, such as a project's packages from an earlier dependency build, are merged once into one image. The image is the elaborator's existing snapshot layout: mapped nodes, their hash table, the name table and the constant index. It is keyed by the artifact hashes it merges and shared through the cache by every process that imports the same set. Merging relocates each row and interns it. It parses nothing, and it is linear in the rows.
- **Modules of the running build.** A lane imports a module another lane built by mapping its artifact as a segment of the term store. Node bytes are read in place. Per process, the lane keeps index entries for the segment's rows, a table that resolves the segment's references into its imports, and redirects for the rows that equal a row of a module outside the segment's closure. Replaying elaboration data and parser entries costs what stock's import costs. The Lean entries region is mapped.

A lane's memory then grows with the index entries and replayed data of the modules it imports, not with copies of their terms. The gate measures the build cgroup's peak anonymous memory, to which mapped pages do not count.

### In the build

A lane publishes a module's artifact by writing it to a temporary file and renaming it into the build's artifact store, named by its artifact hash. The build's module table maps the module to that hash, and is published after the file. A dependent lane imports it only after the publication, and reports the instructions it spends as the module's `restore` records in `trace.jsonl`, which the [8-core span](../../bench/file-build.md) charges to that lane. The dependency lane's artifacts are shared data: a build that produces them publishes them as a generation of the shared data, and project builds import their dependencies from there.

A module the stack fails to build, or whose output differs from stock's, is stood in for by stock's version of it, so that every module is built and measured on imports equivalent to stock's. The kernel installs stock's declarations, checked as any submission, under the module's own index, entered again after the failed build's rollback. The build writes the module's artifact from that committed state, marked as a stand-in, and every importer reads the artifact. Stock's export is read once per stand-in, where the artifact is produced.

Replaying every dependency's kernel section in every process would cost more than the import it replaces, so the sections are replayed once per dependency set into one kernel image, which every process maps, as it maps the elaborator's snapshot. The image is keyed by the ordered section hashes it replays and is equal to their replay. It is made in the build cache, by a kernel worker of its own, before the build forks its lanes.

A build takes its dependencies as a dependency set: a directory of their artifacts and its `modules.txt`, which lists the set's modules in build order, each with its artifact hash. The build's view of its dependencies is made from the set's artifacts alone: their constants from the constants sections, their elaboration data and parser entries from the data and records sections, their import graph from the headers, and the kernel image from their kernel sections. Snapshot and image are keyed by the ordered artifact hashes. Stock's export, metadata and parser export are read only for the project's own modules. The dependency lane builds its parts in import order, each over the set of the parts before it, and publishes the union as the shared dependency set, which project builds take.

### Where stock's data is read

- producing a stand-in's artifact, as above;
- the compatibility check, which compares a built module with stock's export of it, as comparison data and never as an import;
- generating the seed toolchain, where stock's LeapMeta runs over Lean core before the first Leap-built LeapMeta is available.

A complete `LEAP_TOOLCHAIN` set includes Lean core and `LeapMeta`. The runtime maps their IR and extension entries from the artifacts' entries regions, and the native compiler uses the same IR. A core build's `--parser-bootstrap SET` takes builtin parser state and initializer declarations from the previous toolchain set. In a build over a complete artifact toolchain, the search path supplies comparison and stand-in inputs when the job requests them.

## Builds on

[A Lean stack in Rust](rust-stack.md), [content-addressed declaration store](content-addressed-store.md), [the `.olean` format](../refs/olean.md), [leap-kernel](../../kernel/README.md), [file builds](../../bench/file-build.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| How large is the kernel section next to the elaborator's terms section, and does a shared term section pay? | Write both for the CompPoly closure and compare bytes and import instructions per module. |
| How many rows of a module equal rows of modules outside its closure, and so need per-process redirects? | Count them while writing Mathlib's artifacts in one process. |
| Is per-process index building cheap enough for Mathlib-sized builds, or should a running build periodically merge published modules into a new shared image? | Measure restore instructions and anonymous memory per lane on the dependency lane at 8 lanes. |
| Does cross-context verdict reuse by block address pay for its locality proof? | Edit one proof in a CompPoly module, count the blocks whose address changes downstream, and measure the kernel instructions reuse would skip. |

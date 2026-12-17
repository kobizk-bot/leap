# Memory architecture

A full build's peak memory, its anonymous memory and the page cache it reads from cold caches (`bench/cgroup-anon-peak.py`), must be at or below stock's `lake build` of the same project on the same machine, and the design must not give up speed it does not have to. This is where the memory of a full 8-lane build goes and the architecture that brings it under stock's.

## Where it goes

The census measures full builds on one xlarge (AMD EPYC 9455, 16 cores, 31 GiB), on CPUs 0-7, with the measured build. `bench/memory-census/run.sh P` runs it: it samples every process's smaps every 5 s, compares the lanes' page frames with the zygote's, and logs each startup phase's resident memory. `stock.sh P` measures stock's cold `lake build` against the pinned built dependencies the same way. The table gives the peak sample's Pss in GiB; wall times are from runs without the page-frame comparison, which slows a build.

| | Aeneas | CompPoly | CompStark |
|---|---|---|---|
| **ours: peak Pss** | **12.1** | **16.2** | **17.8** |
| lanes' private anonymous memory (8 lanes) | 8.1 | 10.1 | 10.6 |
| kernel workers' heaps (8) | 1.35 | 2.4 | 2.9 |
| zygote heap, shared by the lanes | 0.2 | 0.2 | 0.2 |
| mapped files | 2.1 | 2.9 | 3.7 |
| wall time | 118 s | 90 s | 161 s |
| **stock: peak Pss** | **4.75** | **6.83** | **10.33** |
| lean processes' heaps | 3.6 | 5.1 | 8.2 |
| lake's heap | 0.15 | 0.16 | 0.26 |
| mapped .olean files and libraries | 0.85 | 1.35 | 1.65 |
| wall time | 147 s | 202 s | 222 s |

The mapped files at the peak, Pss in GiB (the largest mapping's size in brackets):

| | Aeneas | CompPoly | CompStark |
|---|---|---|---|
| dependency set's kernel image, by the 8 kernel workers | 0.65 (0.76) | 1.07 (1.24) | 1.44 (1.80) |
| dependency set's module artifacts | 0.43 (0.91) | 0.64 (1.28) | 0.85 (1.73) |
| term index | 0.17 (0.17) | 0.33 (0.33) | 0.60 (0.61) |
| native code | 0.22 | 0.20 | 0.17 |
| dependency set's elaborator snapshot (nodes, names, constants) | 0.21 (0.44) | 0.25 (0.78) | 0.31 (1.11) |
| the build's own artifacts | 0.14 | 0.21 | 0.10 |
| Lean core's .olean images | 0.22 | 0.12 | 0.16 |

What the numbers say:

- **Lanes keep what they built and restored.** Each lane's private memory grows module after module and is never given back. Aeneas: 0.3 GiB per lane after the fork, 0.9 GiB at the end. CompStark: up to 2.4 GiB in the lanes that build its heavy modules. One process building all of Aeneas alone (one lane) grows from 0.67 to 2.0 GiB and peaks at 2.7 GiB. That is 1.35 GiB of retained per-module state over 270 modules, plus a heavy module's working set. Eight lanes retain 5.2 GiB: every lane restores the project modules it imports from the others into its own heap (66-400 modules per lane, 37-72 M instructions each).
- **The lanes copy half the zygote's heap.** The zygote's heap is 0.41-0.52 GiB at the fork. Comparing page frames, each lane has written, and so copied, 0.15 GiB of it after 11 s and 0.22-0.23 GiB by the end: 1.8 GiB across 8 lanes. The page map cannot tell reference-count writes from the lane's other writes to imported state.
- **A kernel worker's heap is not its imports.** Each of the 8 workers holds 0.15-0.36 GiB. The kernel's own counters put project modules' rows at 2.5 MB, its NbE stores at 2 MB, decoded image pages at 33 MB, decoded term-hint buckets at 25 MB and the views' registry at 10 MB; the base term index is read in place from the image.
- **The kernel image's residency is readahead.** Readahead around the workers' scattered reads leaves about 80% of the image resident in each (the table's numbers); the workers map it for random access, and a worker then keeps 0.06 GiB of it. The elaborator's mapped files lose 0.2 GiB more the same way, but at 21% more wall time, so they keep their readahead. Of the rest, the dependency set's artifacts are about half touched and the term index fully.
- **Stock pays per module, not per lane.** A lean process lives for one module. It maps its imports, builds its import tables and the module's state in its heap, and exits. Stock's peak is the sum of the modules running at one instant. At Aeneas's peak that is one process with 3.6 GiB.
- **What demands pages.** Page faults in the one-lane Aeneas build with page returns disabled, so each page faults once at its first use (`faults.sh`, in a build whose allocator and term store return no pages):

  | Area | Share |
  |---|---|
  | Lean runtime: objects, non-exclusive array copies, Lean code such as bv_decide's AIG and LRAT passes, the interpreter, regions | ~35% |
  | Terms (interning, instantiate, local tables) | 15% |
  | Meta-layer state and handles | 9% |
  | Elaborator | 4% |
  | Discrimination trees | 3% |
  | Environment maps | 2% |
  | Names | 2% |
  | Unattributed | 17% |

  In the 8-lane builds with page returns on, terms are 36% of all faults, because the term store's local slabs are released after each declaration and faulted in again. In CompStark, the kernel's checking threads' NbE working memory is 12%. A build touches about five times its peak in total: most memory is short-lived churn, and the peak is decided by what lives long.

So the gap to stock is structural, not a leak to find. Eight long-lived lanes each accumulate every module they touch, and each of eight kernel workers rebuilds its own view of the same dependency set. Stock's processes live for one module.

## Options

**(a) Imported state as read-only, mapped, persistent objects, shared by every lane.** The dependency set already is mostly this: its snapshot, kernel image and artifacts are mapped, and lean-rt treats objects with reference count 0 as persistent, so reference counting skips them, as stock's compacted regions do. What is not shared:

- The zygote's heap: the import tables and Lean objects built at startup.
- Every project module a lane imports from another lane. It is replayed into the importing lane's heap.

Carrying this to the end means three things:

- Mark the zygote's imported Lean objects persistent before the fork.
- Import a module another lane built by mapping its artifact: its term section as a segment of the term store, its entries region as persistent objects (module-artifacts.md describes this).
- Keep the replayed elaboration data in mapped tables, not per-process maps.

- Memory: removes most of the 1.8 GiB of copied zygote pages, and most of the restored modules' retained heap, about 4 of Aeneas's 5.2 GiB.
- Mapped side: adds what the imported segments map and touch. They replace heap copies of the same terms, so the net is negative as long as a lane touches less than it copies today.
- Speed: a gain. Restoring by mapping replaces 37-72 M instructions of ingest per module, 7-10% of a build's instructions.
- Work: large, across the artifacts worker (format, term-section import), the LLVM worker (persistent objects in the runtime and native code) and meta (extension states).
- It does not remove a lane's own retained state.

**(b) Per-module state freed at module boundaries, or lanes that do not outlive a module.** Two forms:

- Freeing per-module state inside a long-lived lane needs every subsystem to tell what a later module needs from what it does not. Every miss is silent growth.
- A process per module, forked from the zygote, exits after writing its artifact and so retains nothing by construction. Its peak is the sum of the modules running at one instant, as stock's is, but on one shared import.

The second form depends on (a). Today each module would replay its whole project closure, about 100 modules at 37 M instructions each for a late Aeneas module, roughly 1 T instructions per build against today's 0.9 T. With import by mapping, the per-module cost is the fork, the faults on the zygote pages it touches (with persistent imports, only its own writes) and the per-process index entries of its imports. The index is the open question: the term store is hash-consed, and every process needs index entries for the terms it can reach (module-artifacts.md). Building them for a module's whole closure on every fork must cost much less than the replay it replaces. Otherwise the index itself has to be shared: built into the artifacts or the dependency set's image, read in place.

- Memory: removes the retained growth, 1.35 GiB in one lane and 5.2 GiB in eight for Aeneas, and the per-lane baseline. What remains is the shared import plus the working sets of the modules running at the peak. On one lane those spike 0.1-0.7 GiB above baseline for Aeneas, much less than stock's 3.6 GiB process.
- Speed: costs the warm per-lane caches (stock has none either) and adds a fork per module. It gains what restore costs today.
- Work: medium on top of (a). The scheduler forks from the zygote instead of feeding long-lived lanes. Crash recovery, retirement and memory admission become per module, which they already partly are.

**(c) One multi-threaded process sharing one immutable import.** Memory is the best of the three: one import, no copy-on-write, per-thread module state freed with its thread. The costs:

- The runtime's reference counts are not atomic, so objects reachable from two threads have to be marked for atomic counting, as Lean does. The import being persistent covers the large part.
- The elaborator's process-global state has to become concurrent or per-thread: the term store and its hash-cons index, names, caches.
- One crash or a stack overflow in any module ends the build, where today a lane dies alone and its modules are rebuilt.
- Speed: potentially the best (no forks, shared caches), but every shared structure's synchronization costs on the hot paths.
- Work: the largest by far, across every subsystem, with no intermediate state that ships.

A shared kernel for all lanes is (c) on the kernel side alone. It would need the kernel's single journal (checkpoints, tentative layers, module rollback) split per open module: the deepest part of the kernel's proof model. It is not proposed. The kernel's share is reached through the views and the image instead (step 2).

## Proposal

(a) then (b) as a process per module, in steps that each land and are measured with the census. What each step's measurements have shown so far:

1. **What lanes copy from the zygote.** A lane copies 0.16-0.22 GiB of the zygote's 0.40 GiB heap (page map). By owner range, about 13% of that is lean-rt's function tables, entries and object chunks. The rest is the elaborator's Rust heap. Marking the zygote's Lean objects persistent marks only 37k objects and leaves the copying unchanged, and so does returning the zygote's free memory to the OS before the fork. The writers, by call stack, are Rust persistent structures that every lane updates in place: the `im` maps of `info::Views` (its reducibility index), `MatcherInfo`, shared vectors, discrimination-tree nodes, and the meta layer's import layers. Their reference counts and node copies write the zygote's pages. Each gets a frozen imported base and a per-lane overlay (build-speed for the elaborator's, meta for the meta layer's).
2. **The kernel workers' heaps.** The workers map the dependency set's kernel image for random access (Aeneas: 0.49 → 0.07 GiB of Pss over 8 workers). The kernel's counters account for about 75 MB of a worker's ~0.15 GiB of heap: decoded image pages 33 MB, decoded term-hint buckets 25 MB, the views' registry 10 MB, NbE stores 2 MB, with the base term index read in place from the image. Collecting the worker's freed memory after each module leaves its heap unchanged, and its term-conversion memo is empty, so the other ~70 MB is in structures no counter covers yet.
3. **Cheaper imports** (the artifacts worker). A restore retains only ~140 KiB of state, so restores are not what lanes accumulate: returning ingest's transient memory after each restore leaves the peak unchanged. Step 3 is the gate for step 5's speed instead. A restore costs 48 M (Aeneas), 70 M (CompPoly) and 113 M (CompStark) instructions today. With a process per module, every module restores its project closure: 59, 29 and 39 modules on average. That would add 83%, 60% and 33% of today's instructions. A binary terms section, interned without parsing, is the first cut; the target is a tenth of today's cost per restore.
4. **A shared term index for imported segments** (the artifacts worker and build-speed), if step 3's per-process index entries are a large share of a module's import cost.
5. **A process per module from the zygote** (build-speed). A lane's process builds one module and ends, and the build forks the lane afresh for its next one, so nothing outlives its module. Between forks the zygote installs each published module that an unbuilt module imports, once, and its kernel worker installs the module's kernel section; it then forks a lane for a ready module whose imports it holds, and a kernel worker for that lane from its own. A build restores each module once, in the zygote, instead of each process restoring its imports' closure.

Step 5 is where the memory goes. One process building a whole project already peaks at stock's Pss or under: Aeneas 4.73 GiB (stock 4.75), CompPoly 6.15 (6.83), CompStark 6.59 (10.33), at 2.2-3.4× stock's wall time. Eight lanes multiply what a long-lived process keeps: one process grows to 3.3-4.1 GiB by the end of a build, while a module's own working set, its peak above the process's state when it starts, is small:

| | median | p90 | p99 | largest |
|---|---|---|---|---|
| Aeneas | 1 MB | 65 MB | 0.51 GiB | 1.73 GiB (BvTac) |
| CompPoly | 1 MB | 44 MB | 0.22 GiB | 1.58 GiB (BF64.Basic) |
| CompStark | 5 MB | 70 MB | 0.37 GiB | 2.26 GiB (PackedBabyBear) |

A process per module, measured: full 8-lane builds on one xlarge, measured build, every module built and compatible, against the long-lived lanes before it and stock's lake build:

| | peak Pss (GiB) | wall (s) | instructions | 8-core span | stock: peak, wall |
|---|---|---|---|---|---|
| Aeneas | 11.60 → 6.69 | 74 → 139 | 1,120 → 2,705 G | 372 → 626 G | 4.75, 147 |
| CompPoly | 14.81 → 6.95 | 94 → 148 | 1,617 → 3,204 G | 306 → 434 G | 6.83, 202 |
| CompStark | 16.89 → 10.82 | 152 → 166 | 2,072 → 3,048 G | 567 → 608 G | 10.33, 222 |

The peak falls by 36-53% and the wall time stays under stock's, but in that form each process restored its imports' closure: a build restored 8,000-16,000 modules where long-lived lanes restored 1,000-1,900, which is the instructions' growth. The zygote's installs bring that back to one restore per module and the zygote's kernel worker to one kernel import per module. On a large VM (8 cores, measured build, every module compatible), process per module with restores in each process → with the zygote's installs → with the zygote's kernel worker:

| | wall (s) | instructions | 8-core span | peak Pss (GiB) |
|---|---|---|---|---|
| Aeneas | 298 → 189 → 139 | 2,074 → 1,645 → 1,417 G | 527 → 435 → 373 G | 7.20 → 6.82 → 6.10 |
| CompPoly | 435 → 402 → 249 | 3,168 → 2,628 → 2,328 G | 502 → 449 → 387 G | 7.83 → 7.91 → 7.56 |

Aeneas's span is its critical path, a chain of modules elaborated and compiled one after another. With the kernel worker forked, the kernel workers hold 0.3 GiB of Aeneas's peak instead of 1.2 GiB; the peak (6.0 GiB, near the build's end) is the lanes' anonymous memory, 0.3 GiB each, and 2.4 GiB of mapped files: the dependency set's artifacts and snapshot, Lean core's .olean images, native code and the term index.

6. **Reading fewer file pages** (the artifacts worker). From cold caches every file page a build reads counts, readahead included. Artifacts, their entries regions and the snapshot's tables are mapped without readahead, a section read whole is requested whole, and the imported function directory is restored and asked for auxiliary declarations' images without reading any image's IR: on Aeneas the build's file pages fell from 3.8 to 2.0-2.2 GiB and its peak from 7.1 to 5.2-5.5 GiB, level with stock's 5.5 (1.7 of it file pages), no slower. The base hint index below, and imported functions' signatures decoded from a packed copy beside the startup directory rather than from the images' IR, bring the peak to 4.7-4.9 GiB, its file pages to 1.55-1.75 GiB, at or under stock's. Of what leap-elab and its kernel workers still read on Aeneas, 1.28 GiB, the major faults put a fifth in the kernel's base hint index, an eighth in the elaborator's term store (`base_find`, whose hits read the found node in `nodes.bin` to compare it), and 6% in decoding imported functions' IR signatures on their first call.

   The kernel's base hint index is a hash table of 16M slots (`HINT_TABLE`, 128 MiB) over the hint records (`HINTS`, 127 MiB). Interning a node whose children are all base nodes probes it: 5.4M probes on Aeneas, 62% of them misses, the hits on 52K distinct base nodes, half of the hits on 667 of them. Hash order spreads both over every page, so the build reads the whole table and half the records; a membership filter would take only the misses off the table, and the hits alone keep about 80% of its pages resident. Keyed instead by the probed node's first child (a constant node by its constant, the other leaves in one bucket), the index is a dense directory of bucket offsets by key (36 MiB) and per key a bucket of (hash, id) records sorted by hash (64 MiB), the records of equal hashes in today's chain order, so a lookup finds the same node: every base hint lies in its key's bucket and `matches_hint` decides as now. Replayed on the Aeneas build's probe log, the lookups read 14 MiB of directory and at most 31 MiB of buckets, against 195 MiB today. It replaces `HINT_TABLE` and the records' chains in the image (`kernel/src/hint_index.rs`): a load checks the directory's length against the node and name counts and its last offset against the records, a lookup bounds every offset and id, and the image's writer is tested to find every hinted node through the index as hash-consing finds it, through an image written twice, with fingerprints equal in their low word. A lookup returns a base node only when `matches_hint` accepts it, so the index decides sharing, never a term's identity: no kernel decision reads a miss as absence. A failed lookup appends a new node (`Storage::node`), and where the kernel compares handles (`nbe.rs`'s spine and domain comparisons, `inductive.rs`'s parameter and reduction checks) differing handles only make it check more, by conversion or by inference, never conclude that two terms differ.

7. **Built modules mapped from their artifacts** (the artifacts worker; the kernel side the kernel coordinator; the info layer's tries meta). At Mathlib's scale the zygote's installs are the memory. A whole cold Mathlib build (9,031 modules, 8 lanes on CPUs 0-7 of an xlarge) peaks at 15.7 GiB, 13.4 of it anonymous and 2.3 file pages, in 51 min. Stock's 8-way cold `lake build Mathlib` peaks at 5.0 GiB (3.8 anonymous, 1.2 file pages) in 71 min. At our peak sample, the anonymous memory is held as follows:

   | | GiB |
   |---|---|
   | zygote, shared by the lanes (0.16 of it its own) | 4.4 |
   | base kernel worker, shared by the forked workers | 1.66 |
   | the 8 lanes' private memory | 4.5 |
   | the 8 forked kernel workers' private memory | 1.3 |

   **The zygote and the base kernel worker (6.1 GiB).** Stock holds nothing like this in any process. A stock process maps the .olean files of its imports, which the build wrote, and builds the extension states for them in its own heap. The zygote instead holds every built module installed so far in its heap. At the end of the build (meta's heap profile) that heap is 2.75 GiB. Installs account for 2.18 GiB of it, 0.24 MiB a module:

   | install's share | MiB |
   |---|---|
   | the info layer's discrimination tries | 780 |
   | persisted terms, with the store's tables | 512 |
   | the meta layer's import layers | 232 |
   | other info-layer tables | 220 |
   | environment and module tables | 200 |
   | the meta layer's entry indexes | 90 |

   The profile does not attribute the other 1.7 GiB of the 4.4 GiB resident at the peak. The base kernel worker's 1.66 GiB is the built modules' kernel sections, decoded into its heap (`import_section`), while the dependencies' kernel image is mapped. No artifact page is copied. On a closure of 2,143 modules, every lane maps about 1,800 entries regions, each at the base its header records, none relocated, and no artifact mapping holds an anonymous page. What the zygote holds is therefore its heap.

   **Lanes and forked kernel workers (5.8 GiB).** Their private memory alone exceeds stock's 3.8 GiB of anonymous memory in all its processes. This step therefore brings the peak toward 10 GiB, not to stock's. A lane's private pages are of three kinds: (a) old frames of pages the zygote rewrote while the lane was alive, (b) pages the lane copied itself, and (c) fresh pages where the zygote has none. On a closure of 2,143 modules (four roots, 53 heavy lanes sampled each second by pagemap, the lanes' copies traced from `wp_page_copy`):

   | per lane | median | p90 | sum |
   |---|---|---|---|
   | (a) the zygote's rewrites | 78 MiB | 232 | 5.3 GiB |
   | (b) the lane's own copies | 129 MiB | 171 | 6.4 GiB |
   | (c) fresh pages | 192 MiB | 236 | 9.3 GiB |

   In the heaviest lanes (a) dominates: Analytic.Basic 341 of its 797 MiB, CategoryTheory.Whiskering 352 of 613. (a) goes with the append-only zygote below. (b)'s largest writers run at a module's end, after its peak, and (c) is about a lane's live heap.

   **The design.** Within a build, a built module is installed as a dependency set's module is: its data is read in place from its artifact's mapped sections. The zygote and its kernel worker keep in their heaps only what merges modules, and that only appended to, never rewritten, so a lane alive while the zygote installs never holds old copies of pages the zygote rewrote. Meta's whole-build profile shows the worst per-module peaks are such copies and don't repeat between runs (Sites.Monoidal 339 MiB in one run, 2,518 in the other). By structure, largest first:

   - **Kernel sections (1.66 GiB, the artifacts worker under the kernel coordinator's gate).** The base kernel worker restages: as its installs grow, it writes its whole state as a dependency image and is replaced by a worker that maps that image (below).
   - **Discrimination tries (780 MiB, meta).** Today every view layer holds its own version of a trie, and most of the 780 MiB is the instance trie. That becomes one append-only trie. Each view selects its instances by a bitset computed once per module from the module's visibility rule: a private-name instance is seen only where its module is seen at the private level. The view's other structures are vectors and maps (ext, refl and monotone lemmas, unification hints, coercions).
   - **Persisted terms (512 MiB, the artifacts worker).** The artifact carries its module's nodes in the mapped form of the dependency snapshot's nodes, with references to imported modules' nodes through the module's import table. The zygote keeps only the index that hash-consing needs to find an installed node, appended to as modules install.
   - **Import layers (232 MiB, meta, as part of step 1's frozen imported base).** A layer's state is the fold of every module's entries in the zygote's install order, so it is merged state, not per-module data. The zygote compacts each new layer's new objects into a region of its own, which points into its parent layer's region and holds only the delta. Lanes read the states in place, as persistent objects, and what a lane adds goes to its own heap. An extension whose state holds mutable cells or closures stays in the heap (`holds_mutable_cells`, `closures`).
   - **Per-module tables (the artifacts worker).** These are the records (`add_record`), the environment's and the module tables, and the entry indexes. Each becomes a per-module section of the artifact, mapped, and the zygote keeps a module's offset into it rather than its rows.
   - **Merged indexes (meta).** The views' index (61 MiB) and the namespace index (67 MiB, today an `Rc<Vec>` push per namespace on every install) merge modules, as the tries do, and take the same append-only form.

   **The kernel side: a restaged image.** Today the base kernel worker replays each built module's kernel section into its own arenas (`import_section` → `replay` → `InstalledRows::Owned`), over the dependencies' image, which it maps (`load_bootstrap_mapped`). Restaging keeps that replay and adds one step. Once the sections it replayed since the last image exceed 32 MiB, the worker writes its whole input as a dependency image (`snapshot::write_bootstrap`, with the registry of every section replayed so far, in order). The zygote then starts a new base kernel worker that maps the image and forks the lanes' workers from it. The old worker ends, and its heap goes once the lane workers forked from it end. The new worker is exactly the worker a build would start with if its dependency set held the modules installed so far, so the checking path reads the image through the arenas it reads the dependencies' image through today, with no new storage layer. Mapping each built section in place is the alternative: it puts a per-module table under every node read and changes what a handle is, so it is not proposed. The coordinator's conditions, for the restaged image:
   - **(a) Same environment.** The restaged worker holds what replaying every section would give: the image round trip that the dependencies' image already relies on, over a larger input. Kernel tests replay sections both ways (replay alone; replay, restage, load, replay the rest), restaging twice, the second image over the first's mapped rows. They compare every name, level, node and declaration, identity included, the views' copies and the checked module's section, and check over the restaged input a module that mints a copy of a builtin's name. A fixture build whose worker restages after every module it installs builds every artifact byte for byte as one that never restages, and `bench/restage-check.sh` compares a project's builds the same way.
   - **(b) Nothing `replay` does is dropped.** Every section is still replayed once, with every check and side effect it has today: the reader's bounds and `reader.end()`, `read_references`, `read_directory` with provenance, duplicate and identical-redeclaration handling, `builtins::validate`, `literal_dependencies`, the dependency and hint indexes, module views and ownership. The restage serializes the input after those replays. The load checks the registry against the expected ordered replay and toolchain (`decode_bootstrap_registry`). The restaged worker is a new process with empty stores and caches, so no warm store can serve a stale resolution across the context generation.
   - **(c) References.** Unchanged: sections bind their imports by content (digest and member) at replay, as now, and the image's registry identifies each module by index and digest.
   - **(d) Bytes.** The image is written to a temporary file in the build's private directory and renamed into place, never rewritten. It is loaded through `Image::load`'s validation, as the dependencies' image is. Only the build's processes can open it for writing, and none does after the rename.
   - **(e) Handles.** Handles never cross processes. A lane's kernel worker is forked from one base worker and keeps that worker's handles for its life. A restage creates a new process with the image's handles, and only committed modules are in an image, so nothing in it is rolled back.
   - **(f) The interface the proof sees.** Nothing on the checking path changes. What changes is the image's encoder, which must stream to the file: today `encode(input)` builds the whole image in memory, which would put the image's size on top of the worker's heap at the build's busiest point. The worker also gets the restage request. If the encoder is in the extraction pin, that is the one proof-facing change.
   - **(g) Speed.** A restage costs one encode of the whole input, and the checks of a lane forked after it read its imports' rows through the mapped path, decoded on access. Whole cold Mathlib restages 11 times, 221 G instructions of encoding, and its checks take 8% more: its peak falls from 14.46 to 12.32 GiB for an 8-core span 2.4% longer. Aeneas never reaches the threshold.

   A loaded image is trusted: its rows are installed without being checked again. The design's risk is therefore the encoder, which restaging runs several times mid-build, on a live input, and which must now stream. What the code holds to, beyond (a)–(g):
   - **One encoder, writing to a sink.** The streaming encoder produces the same bytes as today's `encode`, and its encoding logic does no I/O of its own: the sink is its only effect. The change shows byte-identical images against main's encoder on the suite's inputs, on a real dependency set and on an image-over-image input. The suite's round-trip tests run through the sink into a `Vec<u8>`.
   - **The round trip covers the whole `Input`.** Every field of `Input` and `Environment` is accounted for as in the image, rebuilt at load from it, or empty in a base worker (with the reason). That covers the module registry and ownership, the views and the routes of minted copies with the view generation, `string_package`, the install counters behind the context generation, the hint and dependency indexes, and provenance. The differential test continues past the restage: replay k sections, restage, load, replay the rest and check a module on a forked worker. Against replaying everything without a restage, it compares environments, module digests, verdicts and the checked module's artifact. One module in it must not import the owner of a builtin, so that it mints copies.
   - **A restage only from a settled input.** The base worker refuses a restage while checks are queued or pending, after a poisoning, with a checkpoint open, a module view entered or a mask set (`ensure_quiescent` and the refusals it lacks, each tested). A refused restage is skipped, never forced.
   - **The build's result does not depend on restaging.** A whole build's artifact digests are identical with restaging off, at the chosen threshold, and at a threshold that restages every few modules. That last is the stress test, run on Aeneas before review.
   - **Old and new base workers coexist.** A section depends on content addresses only, never on a handle or a position in a worker's arenas, so a section a lane made under the old worker replays identically into the new one. An image file is written once under a fresh name, never reused, and unlinked once the new worker has mapped it, so the file goes with the last mapping. The old worker ends once the workers forked from it have; the zygote ends a lane's kernel worker when it reaps the lane, so no forked worker waits for a lane that ended before connecting. A new worker runs `/proc/self/exe`, the build's own binary, even if the file at its path was replaced during the build.
   - **The zygote supplies the load's expectation.** `decode_bootstrap_registry` checks the image's registry against the sections the zygote sent, in order. A mismatch refuses the new worker, and the zygote keeps the old one.

   **What a restaged worker holds.** A restaged worker loads its image as a build's startup loads its dependencies' image, and is then told the build's modules the image lacks, as the startup is. The fields of its `Input`:

   | field | in the restaged worker |
   |---|---|
   | `t` (nodes, meta, levels, hint index, free-variable nodes), `env` (declarations, names, name maps), `count` | in the image |
   | `views`: modules, their names, parents and closures, owners and declaration rows, copies and `repeated`, installed artifacts with their rows | rebuilt at load from the image's registry (`decode_bootstrap_registry`) |
   | `views`: the build's other native module names | named again by the zygote after the load |
   | `views`: the current view (`current`, `local`, `minted`, `partial_definitions`, `next_row`, `direct_imports`, `installed_blocks`) | empty: a restage is outside any module |
   | `views.generation`, `string_package`, `fingerprints`, `dependencies`, `dep_graph`, the universe-scope memos, `stores`, `checks`, `env.checking_cache` | memos of a process, empty in a new one: nothing holds an older generation, and entering a module clears the dependency walk and `string_package` |
   | `views.read_copy_component` | false: only the export reader sets it, and a file build's base worker reads no export |
   | `jobs`, `pending`, `pending_batch`, `clique`, `transaction`, `transaction_failed`, `dependency_undo`, `defer_submit`, `recording_deps` | empty: the restage requires a settled input (`ensure_quiescent`) |
   | `names`, `levels`, `exprs` (export indices) | empty: the base worker reads only sections |
   | `threads`, `large_checking_release`, and the worker's `Kernel.to` | as in every new input: one thread, no release pending, an empty translation memo |
   | `env.synthetic_installs`, `context`, `context_source`, `generations` | the spelling context's memo. A check's engine takes its job's context, which `Input::context` computes from the input's own environment, and a new input starts with `context_reset`, so a restaged worker's first context resolves every spelling in the loaded environment; a check on the parser resolves them in the environment at each lookup (`Context::LIVE`) |

   An image's writer may name modules it has not installed: a build names all of its own at startup, before their sections come. The image records the installed ones, and its reader requires exactly those (`bootstrap_layout_writable` against `bootstrap_layout_matches`). Entering a module view requires an open checkpoint, which `ensure_quiescent` refuses, so a settled input has no view entered, and no mask: partial axioms are masked only in an entered view.

   **A metric decision for Leap main.** Memory that the build writes into files it maps shared (the persisted terms' `.leap-terms` slabs today, and an index appended as modules install) counts in neither part of peakMemory: it is not anonymous, and it is page cache never read from disk. Artifacts written once and then only read are stock's .olean files' analogue: clean, evictable, and resident only where touched. A mutable index kept in a build-written file is not, and should count as anonymous memory. The metric needs that rule before this step's numbers are compared.

   Measure: the whole cold Mathlib build's peak and its census, against the 15.7 GiB and the table above, per structure as it lands.

Option (c) is not proposed: it reaches the same memory as (a)+(b) at the largest cost and loses per-module crash isolation.

## Open measurements

- Each project's peak Pss and wall, median and spread over three alternating runs against stock's, sampled every 0.5 s (`bench/memory-census/peaks.sh`). With the zygote's installs, before its kernel worker: Aeneas 6.40 GiB (6.27-7.34) against stock's 4.79, wall 84 s against 133; CompPoly 8.20 (8.01-9.38) against 7.40 (7.13-7.46), wall 129 s against 176.
- What a lane's 0.3 GiB of anonymous memory at Aeneas's peak is made of, and which of the mapped files' 2.4 GiB a module needs.
- The kernel worker's ~70 MB of heap outside every counter (step 2).
- Step 3's restore instructions per module, by part, against the target of a tenth of today's.
- The copied zygote pages after each overlay of step 1.
- What the heaviest modules' working sets are made of (BvTac, BF64.Basic, PackedBabyBear).

# Kernel proof: coordinator notes

Coordinator-only notes for the leap-kernel correctness proof, kept current-state: edit in place, never append history. The coordinator thread is `150cff60-70e5-4c5a-bc88-7107551809b4`. Technical content lives in the plan (`lab/ideas/kernel-soundness/` on `stateful-layer-plan`) and in the Lean; this file records who does what, standing rules, and open items.

## Goal and standing directives (Gregor)

- Prove `kernel_sound` for the frozen kernel with no unproved premises and no in-house kernel code taken on trust. The kernel stays safe Rust.
- Wall time is the speed goal.
- The kernel is frozen at `fd7185ea7f` (main `5871502385`). Kernel changes land only as proof-fix trains: both reviewers accept, an A/B runs at the exact landing SHA, then W3 re-extracts.
- Gregor decides only human-level matters: weakening or narrowing the end statement, additions to the trusted base, budget and worker count. Strengthening the theorem is never a question for him. Present decisions in plain terms (trust, scope, budget), not proof internals.
- Writers (Neon) write statements and drill into the riskiest parts of their blueprint ("rest of the owl"); provers (Claude Opus) prove. Writers never get proof tasks, provers never write statements.
- Each writer/prover pair shares one VM and builds in parallel in separate worktrees.
- Neon is reserved for the highest-impact work: statement writers and the Astra reviewer. GPT/Codex is usage-limited. Before any provider switch, confirm which instance actually threw the error and move only that thread.
- Don't grow the workforce or start sub-agents without asking.
- Standard-library trust is a standing rule, not a per-case question for Gregor: the proof may assume the behaviour of Rust's std, as long as each assumption is minimal and stated generally, so any project relying on std could reuse it, and is not tailored to what leap needs from the method. The reviewers apply this rule and decide; Gregor only hears about trust that falls outside it, such as in-house code or narrowing the theorem.
- Use `leap build` for Lean work once leap supports Lean 4.36. The proof projects are on v4.36.0-rc2.
- Never compile on the host; use Boat VMs (see `AGENTS.md` and `agents/WORKER-RULES.md` on main).

## Team

Thread ids are `thread:delegated-task:command%3Amcp%3A<parent>%3Adelegate-task%3A<id>`.

| Role | Model | Thread (parent/id) | VM |
|---|---|---|---|
| Reviewer Fable | claude-fable-5-2 | `37d3bf6e…/ac4f0e30-22fd-4a3a-9353-10cdcc6cda79` | — |
| Reviewer Astra | antigravity-2 gemini-4-neon high | `37d3bf6e…/c951782d-757b-4386-bc1c-f81319039fb7` | — |
| Writer 2a (stateful layer, host) | antigravity-2 gemini-4-neon high | `3e86102d…/2d108207-60dc-4605-8802-e31317c6ef5b` | `bx_t6mds7jz` |
| Prover 2b (term store, Rep) | Claude Opus 5.5 | `3e86102d…/91bedd99-97f4-4aea-80a5-cbb33e86d9e9` | `bx_t6mds7jz` |
| Writer wave 1 (inductive, M3) | antigravity-2 gemini-4-neon high | `a7c380e0…/9ae44238-92bc-4f94-892c-b46a366ff5aa` | `bx_68r2wyua` |
| Prover 1c | Claude Opus 5.5 | `5eba6058…/752ed2ad-4113-42d1-a9be-f4273344924a` | `bx_68r2wyua` |
| W3 (extraction, host generator, gates) | Claude | `46c6e8ad…/9963b1db-b438-4f26-a2aa-9b0ec7e94696` | `bx_uuagwf4u`, `bx_by5gqtzm` |
| Lead (kernel speed on leap entry points) | Claude Opus 5.5 | `46c6e8ad…/92aa38f9-ba2b-4998-9351-c6708e810dca` | `bx_fugsrjxd` |

The reviewers decide technical questions jointly: each derives independently, then they compare and send one answer. Hard conceptual questions go to them; the rest is settled within the team. The stall watcher is scheduled task `scheduled-task:2e901586…` with state in `~/code/leap-scratch/stallwatch-kernel` (`paused` lists parked threads). VM alerts go to the thread recorded in `~/code/leap-scratch/remote/vms.tsv`.

## Branches

- `kernel-metatheory`: proof trunk. M6a+M6b, 1c and the green-trunk fix have landed; the full default-target build is green. The release audit registers 6 exports. The interim session-stream claims are retired until `Layered/Stateful` registers its own.
- `stateful-layer-plan`: the plan, co-signed and re-pinned to `fd7185ea7f`.
- `repin-c34cd01426`: the port of the base and stateful layers to the frozen extraction. W3 owns the extraction and generated host files; 2a, 2b, wave 1 and the 1c prover port and prove on it.

## Trusted base (approved)

- Metatheory axioms: `propext`, `Classical.choice`, `Quot.sound`; `K_consistent` adds `Cardinal.exists_inaccessibles`.
- `ExtractionAndHostPremises`: `kernelImage`; `platform64` (`numBits = 64`; scope, Gregor informed); `sizeOfTotal` and `sizeOfUsize` (Gregor approved).
- Standard-library models: `Arc.get_mut`; generic `OnceLock`/`Mutex`/`MutexGuard` rows (Gregor's condition: minimal and generic to the method, nothing about leap's use); the backward `Chars::next_back` and forward `Chars::next` models.
- Extraction externals are uninterpreted non-`Prop` symbols; proof devices are refused in generated cores.

## Open items

- **`refuse_in_cores` gate:** signed by both at `328e59205e` (zero exemptions). Conditions for the generator and audit: the command is last in every checked module; the end statement takes cores only from checked modules; cores never use lemmas stated about source functions.
- **Stateful statements (wave 1):** Inductive, Declare and Flush are design-signed by both. In StepSim, S1, S2 and S5 are signed; S3 is a typo-level fix; S4 (host replay) is 2a's, below. DagSim/Module (`9e97874a21`) are blocked by Astra's D1–D5. D1 is critical: `StepGraphM6`'s begin-module step is unsatisfiable, which would make the module-DAG theorem vacuous. Fable's half of the audit is pending.
- **Writer chain row 16:** `WriterDecodes` covers only the empty registry, while `write_bootstrap` always passes a non-empty one. Owner: 2a states the non-empty registry encoder and the extending branch; the 1c prover proves them.
- **2b:** the push spec is done (`storage_node_spec`/`terms_node_spec` at repin `62a197f5b9`, 0 sorry, no w64 needed). Next it repoints Layered/Terms/* onto the spec, then RepModel → Phys/EngineFrame/Rep → Query. The 1c prover ports Build.lean's comparison half and Meta*/Poly/Cache; 2a ports Layered/Nbe/** and the Check slice.
- **W3:** the derived `Host/Generated/Bodies` cores (lemmas proved by the 1c prover), and the gate fix.
- **Lead:** explain and close the gap between leap-path checking and the arena (see below). Priority item: the 4.36 test `elab/grind_hom_large_coeff.lean` takes over 60 s in `nbe` reducing `CommRing.eq_norm_exprC` on `UInt64` max, and it blocks LP's port (a temporary deviation on `next`). The lead tells LP when the fix lands. Fixes land as `kernel-proof-fixes-2`, gated on leap-path wall time (elab-ab).
- **Host replay soundness (flag 2a-12):** the lower Host layer is green at repin `b4bf133ae7` (wildcard-free over all 25 sites). The upper files (WorkerProgram, Concurrent, NonVacuous, Transfer/*) wait on W3: the `onceLockGetMutBack` site, a real `parse.checkers.Handle`, and the derived `Host/Generated/Bodies` cores. 2b then proves the seams.
- **Module model:** the no-op `declare` refusal rule for import roots is co-signed (plan `c7107a2f90`, a one-line `Step.lean` change by wave 1); it doesn't narrow the end statement. Module.lean and DagSim are unsigned (Fable M1–M6, Astra D1–D5).
- **Port branch behind trunk:** `repin-c34cd01426` lacked the 1c landing, so inductive-block conclusions there were `False`. Wave 1 merges `kernel-metatheory` in. Keep the port merged with trunk after every trunk landing.
- **R1, mutual-block row order:** co-signed. The module model reads rows through `wireRows` (the kernel's order: each type, then its constructors); `BlockRows`, 1c and the single-process model are unchanged, and nothing is added to the trusted base (plan `5488911b9c`). 2a writes the model change and wave 1 switches the two clauses in Module.lean. Module.lean is now read in full; open there: V1–V7, F1–F3, A1–A14, S1–S5.
- **Known kernel bug, not fixed under the freeze:** the image writer allows `2^31 - 1` wide masks and the loader refuses that count (`flat.rs:222`, `>=` should be `>`).

## Performance reference (frozen kernel)

- Arena Mathlib export: 22.9 s wall on 4 threads (same VM), 492 G instructions:u. Quiet 8-core host: 37.6 s.
- Other kernels (earlier snapshot, not re-measured): gruszka 20–22 s / 475 G, nano-lean 33–34 s / 374 G, alien 340 G, lean-jl 361 G, mathgraph 524 G.
- Leap build path, full Mathlib: the check stage is 2,964 G instructions, about 101 s of the 1,530 s build and about 6x the arena. `Mathlib.CategoryTheory` is 990 G. Source: `~/code/leap-scratch/panel/speed-arch/{plan,neon}.md`.

## Process rules

- Messaging: steer first, use auto when no turn is running, never queue. Apply worker changes immediately (interrupt, change, resume). Message only when the recipient must act. Answer agents in their own threads. Workers talk to peers directly.
- Landing on `kernel-metatheory`: both reviewers' independent ACCEPTs at the exact candidate SHA, then a `--no-ff` merge by the coordinator. Nothing with `sorry` lands.
- Kernel trains on main: both final ACCEPTs plus an A/B with `verdict: pass` at the exact SHA (instructions:u 0.1%, median RSS 3%; wall recorded, and gated for parallelism changes).
- Flags are prefixed by stream (`2a-`, `2b-`, `1c-p-`). A change to a signed interface is flagged to both reviewers before anyone builds on it.
- Don't let workers idle waiting for reviews: they fold findings in later and move on to the next item.

# leap-kernel correctness proof: the first attempt (historical, 2026-11-27)

> **Historical record, not current status.** This report describes the first proof attempt on the `kernel-proof` branch as it stood when that work was paused on 2026-11-27: a large body of work (about a million Lean lines) whose approach was then abandoned. The current proof is the refinement proof on `kernel-metatheory`, planned in `lab/ideas/kernel-soundness/` on `stateful-layer-plan`; its coordination state is in `COORDINATOR.md` next to this file.

The proof work is paused. This report covers what is proved, what is open, why the proof is not converging, and the options for continuing. It describes `kernel-proof` at `163810d336` (2026-11-27 12:22 +0100). The proof lives on that branch, under `kernel/verification/aeneas/lean/Proof/`, and its open-input ledger is `kernel/verification/notes/OPEN-INPUTS.md` there.

## Bottom line

- The end theorem `MainTheorem` (`Proof/Spec/Public.lean:146`) is stated against con-leche and type-checks. It is proved only from `SemanticCore`, and `SemanticCore` is proved (`semanticCore_of_parts`) from inputs that are still open.
- The ledger has 121 open rows. Several of them are known to be false as stated, and their fixes are not designed yet.
- The ledger leaves out four hypotheses of the end theorem (see below), so 121 undercounts the open work.
- One row, `SubjectReduction`, stands in for type preservation and uniqueness of typing for Lean's type theory as the kernel implements it. That is a metatheorem on the scale of a research project, and nobody has decided whether it is true in the form we need.
- The proof grew by about 190k lines in the last three days (excluding certificates), while the row count went from 144 to 121.
- There is no credible estimate of the remaining size.

## What is proved

Sizes are Lean lines on trunk. The total is 1,067,826 lines in 4,476 files; 967,410 of them are in `Proof/`.

| Part | Lines | Content |
|---|---|---|
| Proof/Spec | 292,278 | History model, typed replay, public statement, phase readers, grading |
| Proof/Nbe | 268,172 | Evaluator, conversion and WHNF soundness: paired runs, the Lock, origins, the per-rule transports |
| Proof/Native | 187,820 | Native/Nat package; 113,180 of these lines are the Lean 4.35.0 certificate (`Certified/V4_35_0`) |
| Proof/Inductive | 137,603 | Inductive validation, recursor generation, block installation |
| Proof/Reader | 26,490 | NDJSON reader and parser |
| Proof/Artifact | 23,631 | Native import artifacts |
| Proof/Terms | 21,137 | Term store, rewinds |
| Proof/Levels, Proof/Audit | 9,557 | Universe levels, axiom audit |
| Kernel (Aeneas extraction of `kernel/src`, 34,991 Rust lines) | 96,094 | The executable being verified |

The proof uses no `sorry` and no `native_decide`. The last `ProofAudit` run (at `8946cf76c`) found 64,938 declarations and 41 allowed axioms.

These parts are discharged end-to-end:

- the history-model construction from the typed replay (`semanticCore_of_parts` and `mainTheorem_of_components`);
- the Lean 4.35.0 native Nat package, by certificate-guided reflection;
- the semantic-world block laws and constructor laws;
- reserved builtins (False, Eq);
- block constant typing;
- the paired-run families (`WhnfLockT`, `EvalPairT`, `JointFamilies`), given their parts;
- large parts of grading (parameters, index and stored grades, result fit, constructor typing);
- many per-head cases of the application-domain obligations.

The proof grew as follows (lines in `Proof/`, trunk at the end of each day):

| Date | Lines | Open rows |
|---|---|---|
| 11-09 | 160,807 | (no ledger yet) |
| 11-12 | 412,416 | |
| 11-15 | 497,676 | |
| 11-18 | 547,581 | |
| 11-21 | 598,291 | |
| 11-24 | 667,444 | 144 |
| 11-27 | 968,276 (855,096 without the certificate) | 121 |

In the last three days, Spec grew by 88k lines, Nbe by 51k, Artifact by 24k and Inductive by 16k.

## What is open

The rows are listed in OPEN-INPUTS.md on `kernel-proof`. Rows differ a lot in size: a signature row such as `hW` (world completeness) or `semantics` bundles a whole sub-proof, while other rows are one lemma. So the row count is not a measure of the remaining work.

| Area | Rows | Owners | State |
|---|---|---|---|
| FT: evaluator soundness, application domains, SubjectReduction, pin, projections | 31 | FT, pf-apppt-R, pf-majors | The core of the non-convergence. `SubjectReduction` (3 of its clauses are false as stated), `pin`, and the appPt* family (`appPtApp`, `appPtLet`, `appPtEval` false as stated; two classes of `appPtPiSource` false). Its designs S1–S6 are under way: S1 has landed, S3 is green but not landed, and S4 is blocked at its generic producers. |
| Q / M11: module and import replay, world and frame completeness, retained sources | 28 | pf-Q5, pf-modules (stopped), pf-m8 | `TypedAccepts` with native imports, `hW`/`hΔ`/`hleaves`/`hctx`, the CT and M9 signature rows. Most are signature rows that nobody has started. |
| Bridge: grading and phase readers | 23 | pf-Q5, FT | `propositions` (CG:26) and `constructorGrading` are ready on `q5-cg26-propositions`. The opening, override and phase-check rows are open. |
| Bridge: Q prefix and FT semantics | 12 | pf-m8, pf-Q5 | Signature rows about the constructor phase, not started. |
| M8: literals and projections | 9 | pf-m8, kernel-api, pf-apppt-R | `litProj` is blocked on projection coherence, and the parameter-tagged con-leche route is excluded (see below). The String arms wait on the checked String catalogue. |
| Nested | 7 | pf-Q5 | `semantics`, `inputs`, `order`, `transport`, `nestedContainers` (which waits on grading). |
| Other | 11 | various | Public theorem, the legacy Lean versions (parked), the runtime reference, `JointFamiliesCall`, the owner-row inventory, 2 audit externs. |

The end theorem also has four Prop-class hypotheses that the ledger doesn't list. Each is a typeclass on `semanticCore_of_parts`, and no instance of any of them exists:

- `Nbe.WorkerFootprintBatchReplay` (Spec/HistoryWorkerFootprintCore:2310);
- `Reader.ParserNameLifecycle` (Reader/UninterpretedInstallation:85);
- `OrdinaryGenerationReplay` (Spec/HistoryGeneratedRawNames:697);
- `Inductive.ConstructorStateReplay` (Inductive/GenerateConstructorState:143).

Ready but not landed at the pause:

- `q5-cg26-propositions@b486c7b7ef`: gated; it deletes CG:26 and the `constructorGrading` row.
- `s3-headfill@ae44a62748`: S3, green at `aa5f605e8b`; it needs a gate after merging trunk.

## Why it is not converging

Three obstacles keep coming back. Every fix so far has moved them rather than removed them.

1. **The proof-point collapse.** con-leche interprets every proof as one point, and every proof-valued Π as `unitSet` whatever its domain, so `piV E (fun _ => unitSet) = unitSet`. A meaning therefore carries no information about domains. Many obligations need "this argument lies in that function's domain", and they cannot be derived from meanings: two traces can agree on every meaning and still disagree on domains. These counterexamples are written down in `Nbe/InstanceGap`, `binder_domains_point_gap`, the copied off-point ι example (a lambda checked at `Bool → True` used at a `Nat → True` slot) and `counterexamples/copied-oversaturation.ndjson`. The proof has to carry syntactic evidence alongside every meaning: origins, pins, covers, fitted slots and step-addressed copies. That evidence is most of FT and M8.

2. **Origins with no anchor.** Many generic interfaces accept a raw basis: a spine or a projected value with no recorded link to a checked source. Examples are `BasisT.unfold_reduct` and its 5 callers, the off-point ι and quotient reducts, and `PairedContext.iota_side`. Each attempt to make such bases carry the missing fit (`Anchored`, `RunFills`, S1–S6) reaches producers that cannot discharge it. S4 was blocked at ten such sites when the work paused. A one-line rule in the plan ("a neutral head is vacuous") turned out false as soon as projections were involved.

3. **The source-vs-actual relation keeps being reworked.** The relation between the run the proof reasons about and the run the kernel executes went from `Behind` to `ReadsBehind` to `ReadsFirm`, with tag variants, family-head restrictions, `LagResolve` carried arms and `EvalFirmT` beside `EvalPairT`. Each version was refuted by a new example: a stale String wrapper, a `Nat.rec` binder domain that reduces to a Π closure on one side only, and family heads in the carried arms. The binders pin was found false even at paired issuers on the day of the pause.

As a result, statements keep turning out false after work on them has started. There were 29 advisor rounds, and most of them ended in a counterexample and a restatement. The ledger shows the same pattern: the row count falls slowly while the line count rises quickly.

The trust rule also blocks one route. The statement and con-leche are fixed, because changing them would cost a review of the statement. A parameter-tagged structure encoding would have dissolved the `litProj` obstacle, but it is not available, so projection coherence has to go through the harder family-head route.

## Unanswered questions

1. **Is `SubjectReduction` true in the form used?** Its docstring says it stands for preservation of typing under the kernel's reductions and uniqueness of typing up to conversion. Three clauses (`domain`, `retype`, `quotSlots`) are false as stated, and their fix ("trace coherence") has not been designed. Even the true clauses are a metatheorem of Lean's type theory, which is comparable in scope to the rest of the proof and has no budget or plan. From memory, without checking it against this kernel: Carneiro's analysis of Lean's type theory reports that subject reduction fails for the full theory, through definitional proof irrelevance combined with subsingleton elimination (`Acc`). Nobody has checked whether the clauses we use avoid that failure.
2. **How much is left?** No estimate exists. Sizing would need two things: a truth check of each row and each class above, and a size estimate per row, excluding the rows that are false as stated.
3. **Is the architecture right?** The proof simulates the executable kernel through paired source and actual traces, and it relates set meanings back to syntax. That choice was never re-examined. Every obstacle above comes from it: set meanings lose exactly the information that the infer-only re-typing (`value_type`, which calls `spine_type` with `check = false`) and set-theoretic β (an argument must lie in the λ's domain) both need.

## Options

The cost figures are guesses. The current rate gives the scale: about 6 agent workers added 190k lines (plus the 113k-line certificate) in three days and closed a net 23 rows.

**A. Continue as is, after a census.** First spend a day or two on three things:
- decide whether each SubjectReduction clause is true, stated as standalone theorems about con-leche typing;
- truth-check and size every row and the four classes;
- design trace coherence.

Then continue only if the census produces a bounded estimate. The risk is that the census itself finds the remainder unbounded, which is consistent with the last three weeks. Remaining cost if it goes well: 0.5–1.5M more lines [guess].

**B. Re-found the evaluator proof on a logical relation that carries typing.** Relate each value to a set meaning and to its type up to conversion, so the proof never has to recover domains from meanings. This turns SubjectReduction from an input into a lemma of the relation. Spec, Native, Inductive and Reader (about 55% of the lines) mostly carry over. Most of Nbe and the FT and M8 parts of Spec would be rewritten. The statement doesn't change. Cost: on the order of the existing Nbe, 250–400k lines [guess]. The main risk is that the relation's fundamental lemma needs facts about Lean reduction (normalization, confluence) that are open or false for Lean.

**C. Certificate checking.** The kernel, or an instrumented build of it, emits a derivation per declaration in a declarative system, and a small checker proved sound against con-leche checks it. Soundness of a declarative system in sets goes by induction on derivations. It needs no subject reduction and no pairing of source and actual runs, so the Nbe simulation disappears. The history, inductive and native parts carry over. The trade-off is the trusted statement: the theorem would be about the certificate checker, not about leap-kernel's executable, so Gregor would have to review the new statement. Certificates for Mathlib could also be 10–100× the kernel's work [guess]. Proof cost: 50–150k lines for the declarative soundness and the checker [guess].

**D. Kernel changes that remove the need for subject reduction.** The `retype`, `quotSlots` and infer-only parts of SubjectReduction exist because the kernel re-types values without checking their arguments. The kernel could instead record the checked types at check time or re-check arguments, at a measurable speed cost. Kernel changes are within the lead's authority and don't change the statement. This removes some clauses, not all: the δ/ι fills (β needs the argument in the domain) remain. It is a cheaper first step that combines with A or B. Cost: a few kernel changes plus their proof ports, and the speed has to be measured on Mathlib.

My recommendation: if the proof resumes, start with A's census and D's kernel measurement, which take days, not weeks. Decide between continuing and B from their results. Choose C only if Gregor is willing to review a new statement.

## Resume state

Every worker has stopped, with WIP pushed. There are no VM jobs, the land slot is empty, and the hourly and 2-hourly coordination schedules are disabled. The lead's log, the ledgers, the handoffs and the advisor briefs and answers (`LEAD-STATE.md`, `TARGET-*-CURRENT.md`, `HANDOFF-*.md`, `BRIEF-advisor-*`, `ADVISOR-fable-*`) are archived on the host in `~/artifacts/kernel-proof-pause-2026-11-27/`, in `kp-notes.tar.zst`. The same folder has `unpushed-worktree-heads.bundle`, with 10 worktree heads that no branch on origin contains, and `patches/` with uncommitted changes from 7 worktrees. The working rules are in `kernel/verification/notes/WORKING-MODE.md` on `kernel-proof`.

| Worker | Branches at the pause |
|---|---|
| FT | `s3-headfill@ae44a62748` (S3, green), `r0-binders@7bb5da93fe` (WIP) |
| pf-m8 | `pf-m8-r01@dd2dc6f44b`, `pf-m8-familyhead@56ec6173ab`, `pf-m8-s2@b25bd10c18`, `pf-m8-stepA@20124041c9` |
| pf-apppt-R | `apppt-R-whnf@a5f733ecb`, `apppt-R-wip-chase@1d89f841d` |
| pf-Q5 | `q5-cg26-propositions@b486c7b7ef` (gated, ready), `q5-typed-accepts@c5503701c1` (WIP) |
| kernel-api | `conv-pi-derives@6e53c6c99f` (3 file errors), `native-relocation-trunk@09ee44041f`, `kernel-infer-under@9a826b478a` |

Kernel changes on main still waiting for their trunk ports: the K+D Π exposure (`conv_exposed_pis`), `mkletparam` (`3a8df82470`), `infer_under` (`fa2cb41469`) and the native relocation fix.

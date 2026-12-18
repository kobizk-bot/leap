# The kernel's end statement in leap's terms

This is the kernel's end statement, written for a reader who knows Leap's calls into the kernel, Lean terms, and metalean's typing rules, and nothing else.

In Lean it is `Leap.Statement.kernel_sound` (`kernel/verification/refinement/layered/Layered/Theorem.lean`), over the notions of `kernel/verification/refinement/src/LeapRefinement/Statement/`, with the multi-process companion `Leap.Statement.MultiProcess.kernel_sound` (`kernel/verification/refinement/layered/Layered/MultiProcessTheorem.lean`).

It does not mention the kernel's state, its journal, cuts, captured arenas, or world families, and it does not mention the model the proof uses.

Where the Lean text here and the Lean files differ, the Lean files stand.

## The statement

### 1.1 What the reader is given

**The calls.** `Call` and `CallReturn` in `Statement/KernelAPI.lean` specify the session calls and their results. They cover input creation, the four builders for names, universe levels and term nodes, declaration, flush, checkpoint, commit and rollback, the three queries, inspections, the two naming calls and the two memory calls.

**A transcript** lists the calls that returned normally, in return order, with their results.

```lean
structure Event where
  call : Call
  ret : CallReturn call

abbrev Transcript := List Event

/-- `tr` is what some run of build `b` showed: the calls that returned, and their returns. -/
def Runs (b : BuildIdentity) (tr : Transcript) : Prop :=
  ∃ (H : Host sessionABI) (_ : WellBehavedHost H) (r : Run b H),
    b.kernel = extractedImage ∧ r.WellBehavedCaller ∧ r.transcript = tr
```

`Runs` is the only place the kernel's code enters. It says that the extracted kernel, run from the start on these calls (including concurrent process logs where public calls on distinct inputs overlap under Rust's aliasing rule, projected into `tr` in return order), returned these values.

Neither an unwound call nor a still-open diverging call contributes an entry to `tr`. An unwound call (`leaveUnwoundABI`) closes without writeback, releases its lane, and retires its affected receiver `Input` from later public calls (`NoReuseAfterUnwind`), while calls on other inputs (including later calls on the same lane) may continue in `Run b H` (an intentional sound over-approximation of `panic = "abort"` builds, where any panic terminates the process).

A still-open diverging call keeps its lane and open handle uses for good, preventing drops of those handles and admitting only compatible shared calls from another lane. A build with a different kernel image admits no transcript. The host must obey the host laws (`src/LeapRefinement/Host/WellBehaved.lean`) and the caller must respect the handle discipline (`src/LeapRefinement/Statement/Host.lean`).

The universal claim in §1.4 applies to every such run. The assembly proof (`Layered/Stateful/KernelSound.lean` and `Host/SessionRefinement.lean`) gives the inclusion of every concurrent prefix projected in return order.

**Applying the theorem to a release.** `ConsumerCallsCovered` in `Statement/BuildPremises.lean` tests whether each entry in the supplied lists has a session call. Module operations require the wider alphabet of `MultiProcess.ConsumerCallsCovered` in `Statement/MultiProcessAPI.lean`.

Both predicates depend on the lists supplied for the build. [What Leap's kernel guarantee covers](production-applicability.md#call-alphabet-and-release-checklist) gives the separate obligations to match kernel sources, extraction inputs, and effective build settings to the pin, check the calls in each mode's sources, and establish the caller, host, and artifact conditions for that execution.

**Trees.** A name is a structural name. A universe level and a term are trees (`ULevel`, `Term`), and a declaration over trees is `Decl`, with one constructor per kind Leap can submit (`theory/Model/Syntax.lean`). These belong to the statement and not to the model: they are the syntax Leap builds.

**Reading a tree as a Lean term.** `Roles E` says which constant, inductive type, constructor, recursor or quotient primitive of the environment `E` each declared name is.

`Reads E ρ ps Ξ t e` says the tree `t` is the term `e` of `E` (section 1.7 has both in full): a constant is the term of its role at the given universe levels, a numeric literal is the unary numeral of the declared `Nat`, a string literal the corresponding term of the declared `String`, a projection the calculus's projection of the declared structure, and every other node is the same node of the calculus.

### 1.2 What a handle stands for

The builders return handles. Leap can compute what each stands for from the builder calls alone; the kernel also returns handles leap did not build, in query answers and in inspected rows, and leap learns what those stand for by inspecting them. The statement says there is one consistent reading of all of them.

```lean
/-- What each handle of one input stands for at one point of a transcript. -/
structure HandleInterp where
  name : U32 → Option Name
  level : U32 → Option ULevel
  term : U32 → Option Term

/-- `ms i` is the handle interpretation after the first `i` events. -/
structure ValidHandleInterp (tr : Transcript) (ms : Nat → InputId → HandleInterp) : Prop where
  /-- Handle `0` is always the anonymous name and the level zero. -/
  base : ∀ i iid, (ms i iid).name 0 = some .anonymous ∧ (ms i iid).level 0 = some .zero
  /-- A builder's result stands for the node it was given, over what its arguments stand for. -/
  built : ∀ i ev, tr[i]? = some ev → BuilderAgrees (ms i) ev (ms (i + 1))
  /-- An inspection of a name, level or node returns what the handle stands for. -/
  inspected : ∀ i ev, tr[i]? = some ev → InspectionAgrees (ms (i + 1)) ev
  /-- A handle keeps what it stands for, until an `Ok` rollback on that input past the point it was made; calls on other inputs leave this input's meanings unchanged. -/
  kept : ∀ i ev iid, tr[i]? = some ev → (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) → (ms i iid) ≤ (ms (i + 1) iid)
  /-- Calls on another input leave this input's meanings identical. -/
  otherInput : ∀ i ev iid, tr[i]? = some ev → ev.input ≠ iid → ms (i + 1) iid = ms i iid
  /-- An `Ok` rollback returns that input to the meaning at its checkpoint. -/
  restored : ∀ i j ev, tr[i]? = some ev → ev.RollsBackTo tr j → ms (i + 1) ev.input = ms j ev.input
  /-- A declaration the kernel accepted can be read: its handles stand for trees at that point. -/
  declared : ∀ i ev iid raw, tr[i]? = some ev → ev.call = .declare iid raw → ev.ret = .Ok () →
    ((ms i iid).readDecl raw).isSome
```

`BuilderAgrees m ev m'` is, for `mkStrName prefix s` returning `n`: `∃ p, m.name prefix = some p ∧ m'.name n = some (.str p s)` (never satisfied vacuously by `none = none`); likewise a numeric component; for `level u` returning `l`: each child handle reads in `m` and `m'.level l = some …` is the resulting level tree; for `node x` returning `e`: each child handle reads in `m` and `m'.term e = some …` is the resulting term tree.

`InspectionAgrees` is the same existential equations read from the return of `nameKey`, `getLevel` and `getNode`. `≤` is extension of the three maps.

### 1.3 The declarations leap has been told are accepted

Leap can compute this list from the transcript, per input. A declaration is *settled* once a flush has succeeded after it; queries, checkpoints and commits flush.

```lean
/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def settledDecls (tr : Transcript) (ms : Nat → InputId → HandleInterp) (iid : InputId) : List Decl
```

It is defined by one pass over the transcript, keeping a list of declarations each marked pending or settled, and a saved copy of the list per checkpoint token:
- `declare d` returning `Ok`: append `d`, read in the meaning at that point, as pending; if every name it declares is already in the list, change nothing.
- `flush`, a query, `checkpoint` or `commit` returning `Ok`: mark every entry settled. A `checkpoint` also saves the list under the token it returns.
- `rollback` to a token, returning `Ok`: the list becomes the copy saved under that token.
- any call returning `Err`: change nothing.

`settledDecls` is the settled entries. Pending declarations and declarations after a failure are not in it, and the theorem says nothing about them.

### 1.4 The theorem

```lean
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, ValidHandleInterp tr ms ∧
      ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → InterpretedEnv),
        (∀ i (hi : i ≤ tr.length) iid,
          let e := envAt i hi iid
          let ds := settledDecls (tr.take i) ms iid
          EnvWF e.env ∧                                                   -- metalean's typing rules
          Realizes e.env e.roles ds ∧                                     -- 2. accepted declarations
          (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
              InspectAnswerHolds e.env e.roles ds (ms (j + 1) iid) ev) ∧  -- 3a. row inspections
          SubenvConsistent DependencyClosed ds) ∧                         -- 4. consistency, per part
        -- 3b. Queries: certified at their own post-state `envAt (j + 1)`.
        (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
          let e := envAt (j + 1) hj ev.input
          QueryAnswerHolds e.env e.roles (ms (j + 1) ev.input) ev) ∧
        -- Stability: between rollbacks on `iid`, later environments extend earlier ones.
        (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid, i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
          let e₀ := envAt i₀ hi₀ iid
          let e₁ := envAt i hi iid
          EnvExtends e₀.env e₀.roles e₁.env e₁.roles)
```

**Host base (`StdLibAndImagePremises b`).** Pins `b.kernel = extractedImage` (`kernelImage`) and extends `StdLibraryLaws`, the Rust library externals and 64-bit target facts of [stateful-layer-premises.md](stateful-layer-premises.md) §0 (`Statement/BuildPremises.lean`). `StdLibraryLaws` names no build. Pure soundness (`pure_kernel_sound` in `Layered/Stateful/PureSim.lean`) is proved under it alone. The release check of §1.1 is separate from the hypotheses and conclusion of `kernel_sound`.

**0. Non-vacuity (`AdmitsAcceptingAndRejectingRuns (Runs b)`).** There exists a run `Runs b tr₁` that builds `D : Type := Prop`, declares it `Ok`, and flushes `Ok`, and a run `Runs b tr₂` that builds `D : Prop := Prop`, declares it `Ok`, and gets `Err` from `flush`. Both witnesses use the reference host. They establish that the run predicate is inhabited and the kernel can accept a declaration. They impose no progress requirement on every host.

**1. Handles** is `ValidHandleInterp`.

**2. Accepted declarations.** `Realizes E ρ ds` (section 1.8 in full) says that `E` is the environment of exactly the safe declarations of `ds`, in order:
- *every declared name has its type.* For each safe declaration of `ds` and each name it declares with a type, the type's tree reads as a type of `E`, and the name's term in `E` has that type. For an inductive block this is each type former and each constructor at the type leap submitted.
- *definitions unfold and theorems are proved.* A definition's term is convertible to the reading of its value. A theorem's and an opaque constant's value reads as a term of the stated type.
- *nothing else is there.* The entries of `E`, in order, are one per safe declaration of `ds` in order (the four quotient members share one entry), and every axiom of `E` is an axiom declaration of `ds`.
- *unsafe and partial declarations are outside.* They are in `settledDecls` and not in `E`; no safe declaration's reading mentions one.

**3. Queries and inspections.** Queries (`QueryAnswerHolds`) and row inspections (`InspectAnswerHolds`) are split by the environment at which they are evaluated, each for a call that returned normally with `Ok`:
- *Queries* (`whnfUnder`, `inferUnder`, `defEqUnder` at event `j`) flush first, so every declaration present when the query ran is already settled at `j + 1`.

  `QueryAnswerHolds` therefore states the judgment in the query's own post-state `(E (j + 1), ρ (j + 1))`, under every well-formed reading in `(E (j + 1), ρ (j + 1))` of the first `n` binders of the input — matching Lean's kernel, which does not type-check the caller's local context — and, for `whnfUnder`/`defEqUnder`, for input term(s) well typed there.

  A `whnfUnder`, `inferUnder`, or `defEqUnder` answer whose local context or operand mentions a constant that was undeclared or flagged when the query ran has no reading in `(E (j + 1), ρ (j + 1))`, so the clause claims nothing for it.

  For any query judgment established in `(E (j + 1), ρ (j + 1))`, `EnvExtends` carries that typing or conversion conclusion into every later `E i` before a rollback on the same input (without asserting the universal query clause over local contexts or types introduced after `j + 1`).
  - `whnfUnder e n` returning `r`: under those `n` binders, the body of what `r` stands for is convertible in `E (j + 1)` to the body of what `e` stands for, at the input's type.
  - `inferUnder e n` returning `r`: under those `n` binders, the body of `e` has the type that the body of `r` stands for.
  - `defEqUnder a b n` returning `true`: under those `n` binders the two bodies are convertible in `E (j + 1)`. Returning `false` claims nothing.
- *Row inspections* (`InspectAnswerHolds`, an inspection of a declared name at event `j` returning a row) are stated at every later `i > j` before a rollback (`SinceLastRollback tr j i`), over `(E i, ρ i)` and `settledDecls (tr.take i) ms iid`: when that name is a settled safe declaration (or one of its generated recursors), the row is what the rules define for that name — its type reads as the type of the name's term in `E i`, a constructor row is a constructor of its inductive type with the stated field count, and a recursor row is the recursor of its inductive type whose type reads as the calculus's recursor type, whose rules cover every constructor in order, and whose each rule's right-hand side is that constructor's minor applied to its fields and induction hypotheses (so it satisfies the calculus's computation rule without being a trivial self-redex).

  For a settled flagged declaration, the returned row carries `unsafeFlag ∨ partialFlag = true`. For an unsettled (pending) declaration, the clause claims nothing until a later flush settles it at some `i > j`.

**4. Consistency.** `SubenvConsistent DependencyClosed ds` states that for every part `ds'` of the accepted declarations that is closed under what it mentions (`DependencyClosed`) and whose safe axioms are `propext`, `Quot.sound` or `Classical.choice` at their standard statements (`StandardAxioms`), there is a well-formed `InterpretedEnv` realizing `ds'` that is consistent: no closed term of it has type `False` (`∀ P : Prop, P`).

This is the form a theorem's user reads: a declaration whose dependencies use only the standard axioms lies in a consistent environment, whatever else the input has declared. These definitions (`DependencyClosed`, `StandardAxioms`, `Consistent`, `InterpretedEnv`, and `SubenvConsistent`) are in section 1.11.

### 1.5 What the theorem assumes

Nothing about the kernel's behaviour and nothing about how leap calls it. It rests on the base named in [stateful-layer-premises.md](stateful-layer-premises.md), section 0: the toolchain and the extraction, the laws of the Rust library code the kernel calls, the thread and atomic primitives, and the metatheory's axioms.

Two conditions do appear, and both are about what is asked, not about the kernel. Every query answer is claimed for a well-formed local context (the first `n` binders of the input), and a `whnfUnder` or `defEqUnder` answer for input that is well typed under it, because the kernel, like Lean's, does not check a query's local context (`kernel/src/parse/query.rs`).

And consistency is claimed for the standard axioms; for any other axiom leap declares, clauses 1 to 3 still hold and clause 4 claims nothing.

**Why clause 4 is stated per part.** Lean's prelude declares the axiom `sorryAx : (α : Sort u) → Bool → α` (`Init/Prelude.lean`), which is not a standard axiom and has no model. An environment that contains it is inconsistent (`sorryAx False false`), whether or not any theorem uses it, so a clause about the whole accepted list would claim nothing on any build that has declared the prelude.

Clause 4 therefore speaks of each dependency-closed part with standard axioms; the whole list is one such part when its axioms are standard. Clauses 1 to 3 hold regardless of the axioms. The proof states what each kernel check establishes for every dependency-closed part of the rows before it and carries that through the simulation (`Layered/Stateful/PureSim.lean` and `theory/Model/Consistency.lean`). It takes no premise.

Clause 3 for `inferUnder` is true of the kernel because `Input::query` refuses a term that contains a free-variable node and a parameter list with a duplicate (`kernel/src/parse/query.rs`). These are checks of the kernel, not conditions on Leap.

### 1.6 Multi-process extension (snapshots, module artifacts, and views)

When snapshot I/O, `freeze`/`thaw`, import roots, and module artifacts enter the alphabet (`Statement/MultiProcessAPI.lean`, `Statement/MultiProcessHost.lean`, `Statement/MultiProcessSoundness.lean`, and `Layered/MultiProcessTheorem.lean`), cross-process transfer is stated as an **unconditional** companion theorem (`Leap.Statement.MultiProcess.kernel_sound`) over a finite acyclic family of runs `tr₁, …, trₙ` (`∀ k, MultiProcess.Runs b (MultiProcess.UsedSnapshotWrite W k) tr_k`) with causal wiring `ArtifactProvenance` and **no external-root premise**.

Whenever run `tr_k` loads a bootstrap snapshot or imports a module artifact byte vector, `ArtifactProvenance` names a strictly lower-ranked `write_bootstrap` or `commit_module_artifact` site in `F` (under a rank `rank : Model.EventPos → Nat` increasing along each run and along every import and snapshot edge, covering concurrent processes sharing a cache or artifact store) that emitted the exact same bytes, and every `thaw` borrows a `Frozen` value from an earlier `freeze` in the same run.

Then, **unconditionally**, *either* the family contains an explicit BLAKE3 collision between two distinct module sections it wrote (`∃ s₁ s₂ ∈ MultiProcess.emittedSections F, s₁ ≠ s₂ ∧ MultiProcess.blake3 s₁ = MultiProcess.blake3 s₂`), *or* every run `tr_k` satisfies all four clauses (`ValidFamilyInterp`, `EnvWF`/`Realizes` over the settled declarations including loaded/imported ones, carrying the producer's renamed theorem proof terms, in installed order, `CallAnswerHolds` and `MultiProcess.InspectAnswerHolds`, and per-part `Consistent` under `StandardAxioms` via `SubenvConsistent MultiProcess.DependencyClosed`, where if a part contains a quotient type, `MultiProcess.DependencyClosed` also requires it to include every inductive block in the accepted list that declares `Eq` or a numbered copy of `Eq`) together with `EnvExtends`.

The theorem never asserts universal collision-freeness (which is false by pigeonhole) and takes no premise about the kernel: the cryptographic expectation that nobody exhibits a BLAKE3 collision among the sections Leap writes sits once in the trusted base ([stateful-layer-premises.md](stateful-layer-premises.md) §0).

For the snapshot calls the base names one thing more, about the operating system and other processes: a file holds what was written to it, and the bytes of a mapping do not change while an input reads from it. The only condition on the family is about bytes: what a run reads is what an earlier run of the same build wrote.

Bytes that no run in the family wrote are outside it. The kernel has no entry point that fills an input from an export without checking it, and Leap's builds start from `Kernel::empty` (`leap/src/kernel/worker.rs`, `leap/src/meta/realize.rs`) and import only artifacts that Leap's own runs wrote.

### 1.7 `Roles` and `Reads` in full

The trees (`Name`, `ULevel`, `Term`, `Signature`, `Decl`) are defined in `theory/Model/Syntax.lean`. Everything else below is over metalean's calculus: `Env`, `Head`, `Expr`, `Level`, the judgments `E[Γ] ⊢ e : T` and `E[Γ] ⊢ e₁ ≡ e₂ : T` at all rules (`Metalean/Typing/Defs.lean`), and these definitions about an environment:

| Definition | What it is | Where |
|---|---|---|
| `punitEnv` | the seed: the environment of one inductive type `PUnit` | `Metalean/Checker/Value/RawSound.lean` |
| `RoleCoord` | an entry of the environment and one of its components: a constant; a type, constructor or recursor of an inductive block; one of the four quotient primitives | `theory/SessionTheory/Heads.lean` |
| `IndBlockDecor` | per inductive block, the order of each constructor's fields as submitted (`ctorPerm`, `srcFields`) and whether its recursors eliminate into `Prop` only (`onlyProp`) | `theory/SessionTheory/Heads.lean` |
| `LocalContext`, `toCtx`, `letSubst` | a local context whose entries are variables or `let` definitions, the context of its variables, and the substitution that unfolds its definitions | `theory/SessionTheory/Heads.lean` |
| `HeadSpec`, `indHeadSpec`, `ctorHeadSpec`, `quotHeadSpec` | the closed λ-term and type of a type former, a constructor with its fields in submitted order, and a quotient primitive | `Metalean/Checker/Value/PartialHead.lean` |
| `recrHeadSpecWithPerm` | the closed λ-term of a recursor, minors taking fields and induction hypotheses in submitted order | `theory/SessionTheory/Heads.lean` |
| `splitFields`, `TelescopeProjOK`, `canonicalProjTerm` | a structure projection as a term of the calculus (which has no projection node): an application of the recursor, and the condition under which the field can be projected | `theory/SessionTheory/Heads.lean`, `Metalean/Checker/Value/Projection.lean` |
| `listToFinFun` | a list of the right length as a function on `Fin n` | `theory/SessionTheory/Heads.lean` |

```lean
namespace Leap.Statement
open Metalean Metalean.Checker.Value

/-- Which component of `E` each declared name is. `E` starts with one private entry, the seed, which
the reading of projections uses; no name has a role in it. -/
structure Roles {ζ : Sigs} (E : Env ζ) where
  basePrefix : Env.Prefix punitEnv E
  coord : Name → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ n₁ n₂ rc, coord n₁ = some rc → coord n₂ = some rc → n₁ = n₂
  disjointFromBase : ∀ n rc, coord n = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map basePrefix.sigs).position

/-- The seed's `PUnit`, as a head of `E`. -/
def Roles.baseEnvHead (ρ : Roles E) : Head ζ (.inductive PUnit.sig) := Head.here.map ρ.basePrefix.sigs

/-- The closed term of a role at universe levels `us`; `none` when the number of levels is wrong. A
recursor that eliminates into every sort takes the motive's level first. -/
noncomputable def Roles.denote (ρ : Roles E) {ℓ} : RoleCoord (ζ := ζ) → List (Level ℓ) → Option (Expr ζ ℓ 0)
  | .const _ nl η, us => (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s, us => (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c, us => do
      let d ← ρ.indDecor η
      let ls ← listToFinFun us ι.nlevels
      pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s, us => do
      let d ← ρ.indDecor η
      if d.onlyProp then
        let ls ← listToFinFun us ι.nlevels
        pure (recrHeadSpecWithPerm E η s ls .zero d).term
      else match us with
        | l :: rest => do
            let ls ← listToFinFun rest ι.nlevels
            pure (recrHeadSpecWithPerm E η s ls l d).term
        | [] => none
  | .quotTy η, us => (quotHeadSpec E η .type us).map HeadSpec.term
  | .quotMk η, us => (quotHeadSpec E η .mk us).map HeadSpec.term
  | .quotLift η, us => (quotHeadSpec E η .lift us).map HeadSpec.term
  | .quotInd η, us => (quotHeadSpec E η .ind us).map HeadSpec.term

/-- The term of the name `n` at levels `us`. -/
noncomputable def Roles.head (ρ : Roles E) {ℓ} (n : Name) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  ρ.coord n >>= fun rc => ρ.denote rc us

/-- A numeric literal is the unary numeral of the declared `Nat`. -/
noncomputable def Roles.litN (ρ : Roles E) {ℓ} : Nat → Option (Expr ζ ℓ 0)
  | 0 => ρ.head `Nat.zero []
  | k + 1 => do
      let s ← ρ.head `Nat.succ []
      let n ← ρ.litN k
      pure (.app s n)

/-- A list of characters, as a term of the declared `List Char`. -/
noncomputable def Roles.litL (ρ : Roles E) {ℓ} : List Char → Option (Expr ζ ℓ 0)
  | [] => do
      let nil ← ρ.head `List.nil [.zero]
      let ch ← ρ.head `Char []
      pure (.app nil ch)
  | c :: cs => do
      let cons ← ρ.head `List.cons [.zero]
      let ch ← ρ.head `Char []
      let ofNat ← ρ.head `Char.ofNat []
      let n ← ρ.litN c.toNat
      let tl ← ρ.litL cs
      pure (.app (.app (.app cons ch) (.app ofNat n)) tl)

/-- A string literal is `String.ofList` of its characters. -/
noncomputable def Roles.litS (ρ : Roles E) {ℓ} (s : String) : Option (Expr ζ ℓ 0) := do
  let ofL ← ρ.head `String.ofList []
  let l ← ρ.litL s.toList
  pure (.app ofL l)

/-- A level tree over the universe parameters `ps` is the level `u`. -/
inductive ULevel.Denotes (ps : List Name) : ULevel → Level ps.length → Prop
  | zero : Denotes ps .zero .zero
  | succ : Denotes ps l u → Denotes ps (.succ l) (.succ u)
  | max : Denotes ps a u → Denotes ps b v → Denotes ps (.max a b) (.max u v)
  | imax : Denotes ps a u → Denotes ps b v → Denotes ps (.imax a b) (.imax u v)
  | param (i : Fin ps.length) : Denotes ps (.param ps[i]) (.param i)

/-- The tree `t` is the term `e` of `E`, under universe parameters `ps` and the local context `Ξ`.
A tree with a free-variable node has no reading. -/
inductive Reads (E : Env ζ) (ρ : Roles E) (ps : List Name) :
    {n m : Nat} → LocalContext ζ ps.length n m → Term → Expr ζ ps.length n → Prop
  | bound {Ξ : LocalContext ζ ps.length n m} (h : i < n) :
      Reads E ρ ps Ξ (.bound i) (.var ⟨n - 1 - i, by omega⟩)
  | sort : ULevel.Denotes ps l u → Reads E ρ ps Ξ (.sort l) (.sort u)
  | const : List.Forall₂ (ULevel.Denotes ps) us ls → ρ.head c ls = some t →
      Reads E ρ ps Ξ (.const c us) t.wkClosed
  | app : Reads E ρ ps Ξ f f' → Reads E ρ ps Ξ a a' → Reads E ρ ps Ξ (.app f a) (.app f' a')
  | lam : Reads E ρ ps Ξ d d' → Reads E ρ ps (Ξ.snocVar d') b b' → Reads E ρ ps Ξ (.lam d b) (.lam d' b')
  | pi : Reads E ρ ps Ξ d d' → Reads E ρ ps (Ξ.snocVar d') b b' → Reads E ρ ps Ξ (.pi d b) (.forallE d' b')
  | letE : Reads E ρ ps Ξ ty ty' → Reads E ρ ps Ξ v v' → Reads E ρ ps (Ξ.snocLet ty' v') b b' →
      Reads E ρ ps Ξ (.letE ty v b) (.letE ty' v' b')
  | natLit : ρ.litN k = some t → Reads E ρ ps Ξ (.natLit k) t.wkClosed
  | strLit : ρ.litS s = some t → Reads E ρ ps Ξ (.strLit s) t.wkClosed
  /-- A projection out of a structure: `owner` is an inductive type with one constructor `c` and no
  indices, the subject `s'` has that type at parameters `psRaw`, and field `idx` (in submitted order)
  can be projected. The reading is the projection as a term of the calculus. -/
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {Ξ : LocalContext ζ ps.length n m}
      {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
      {ls : Fin ι.nlevels → Level ps.length} {v : Level ps.length}
      {psRaw : Fin ι.nparams → Expr ζ ps.length n} {d : IndBlockDecor E η}
      (hlt : idx < ι.allCtorArity (.inl sSort) c) :
      ρ.coord owner = some (.ind η sSort) → ρ.indDecor η = some d →
      (∀ c' : Fin (ι.nctors sSort), c' = c) →
      Reads E ρ ps Ξ s s' →
      (E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (psRaw p).subst Ξ.letSubst) hi.elim) →
      TelescopeProjOK E η ρ.baseEnvHead sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ →
      Reads E ρ ps Ξ (.proj owner idx s)
        (canonicalProjTerm E η ρ.baseEnvHead sSort c hi ls v psRaw
          (splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩)) s')

/-- `t` reads as `r`, `r` has type `T`, and every other reading of `t` is convertible to `r` at `T`.
A tree with a projection can have several readings, because the projection's term carries the
structure's parameters, which the tree does not; they are all convertible. -/
def TypedReads (E : Env ζ) (ρ : Roles E) (ps : List Name) {n m} (Ξ : LocalContext ζ ps.length n m)
    (t : Term) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop :=
  Reads E ρ ps Ξ t r ∧ (E[Ξ.toCtx] ⊢ r.subst Ξ.letSubst : T) ∧
  ∀ r', Reads E ρ ps Ξ t r' → (E[Ξ.toCtx] ⊢ r.subst Ξ.letSubst ≡ r'.subst Ξ.letSubst : T)
```

These are the model's `Roles` and `Reads` (m1a section 3) with the seed prefix as a field, the rule set fixed to all rules, and the free-variable map dropped: no declaration has a free-variable node, and a query that has one is refused (section 1.5). The model's `Reads` at `.all` and the empty map is this `Reads`, by induction on either.

### 1.8 `Realizes` in full

```lean
/-- What a declaration submits: each declared name with its universe parameters and type. -/
def Decl.sigs : Decl → List Signature
  | .axiom s _ | .definition s _ _ _ | .theorem s _ | .opaque s _ _ | .quotient s _ => [s]
  | .inductive _ types => types.flatMap fun t => t.sig :: t.ctors.map (·.sig)
  | .mutualDefs defs _ => defs.map (·.sig)

/-- A declaration with no `unsafe` or `partial` flag. -/
def Decl.safe : Decl → Bool
  | .axiom _ u | .opaque _ _ u => !u
  | .definition _ _ _ s => s matches .safe
  | .theorem .. | .quotient .. => true
  | .inductive _ types => types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)
  | .mutualDefs .. => false

/-- A safe declaration that adds an entry to the environment: every one except `Quot.mk`, `Quot.lift`
and `Quot.ind`, which are components of the entry that `Quot` added. -/
def Decl.addsEntry : Decl → Bool
  | .quotient _ .type => true
  | .quotient _ _ => false
  | d => d.safe

/-- The value submitted for the declared name, and whether the name unfolds to it. -/
def Decl.value? : Decl → Option (Term × Bool)
  | .definition _ v _ _ => some (v, true)
  | .theorem _ v | .opaque _ v _ => some (v, false)
  | _ => none

def Decl.isTheorem : Decl → Bool
  | .theorem .. => true
  | _ => false

/-- A declaration's universe parameters as its own level arguments. -/
def ownLevels (ℓ : Nat) : List (Level ℓ) := (List.finRange ℓ).map .param

/-- `s.name` is a constant of `E` at the type leap submitted. -/
def Declared (E : Env ζ) (ρ : Roles E) (s : Signature) (val : Option (Term × Bool)) (isThm : Bool) : Prop :=
  ∃ (_ : s.params.Nodup) (A h : Expr ζ s.params.length 0) (u : Level s.params.length),
    -- the submitted type is a type, and a theorem's is a proposition
    TypedReads E ρ s.params .nil s.type A (.sort u) ∧ (isThm = true → u = .zero) ∧
    -- the name's term has that type
    ρ.head s.name (ownLevels s.params.length) = some h ∧ (E[.nil] ⊢ h : A) ∧
    -- a submitted value has that type, and a definition is convertible to its value
    ∀ v unfolds, val = some (v, unfolds) →
      ∃ w, TypedReads E ρ s.params .nil v w A ∧ (unfolds = true → (E[.nil] ⊢ h ≡ w : A))

def quotRole (η : Head ζ .quot) : QuotKind → RoleCoord (ζ := ζ)
  | .type => .quotTy η | .ctor => .quotMk η | .lift => .quotLift η | .ind => .quotInd η

/-- An inductive declaration is one inductive block of `E`: its types are the block's types in order,
each type's constructors are that type's constructors in order with the submitted field counts, and
the generated recursors are the block's recursors: `T.rec` for each type `T`, and for a block with
nested occurrences `T₀.rec_k` under the first type for the `k`-th auxiliary type. -/
def BlockOK (E : Env ζ) (ρ : Roles E) (np : Nat) (types : List IndDecl) : Prop :=
  ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (hs : types.length = ι.nsorts),
    ι.nparams = np ∧
    (∃ d, ρ.indDecor η = some d) ∧
    (∀ i : Fin types.length,
      let t := types[i]
      let s : Fin ι.nsorts := i.cast hs
      ρ.coord t.sig.name = some (.ind η s) ∧
      ι.nindices s = t.indices ∧
      ρ.coord (.str t.sig.name "rec") = some (.recr η (.inl s)) ∧
      ∃ hc : t.ctors.length = ι.nctors s,
        ∀ j : Fin t.ctors.length,
          ρ.coord t.ctors[j].sig.name = some (.ctor η s (j.cast hc)) ∧
          ι.allCtorArity (.inl s) (j.cast hc) = t.ctors[j].fields) ∧
    (∀ t₀, types.head? = some t₀ → ∀ a : Fin ι.nnested,
      ρ.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr η (.inr a)))

/-- Each kind of safe declaration is that kind of entry. A theorem and an opaque constant are both
a constant whose value the calculus does not keep. -/
def KindOK (E : Env ζ) (ρ : Roles E) : Decl → Prop
  | .axiom s _ => ∃ η, ρ.coord s.name = some (.const .axiom s.params.length η)
  | .definition s _ _ _ => ∃ η, ρ.coord s.name = some (.const .def s.params.length η)
  | .theorem s _ | .opaque s _ _ => ∃ η, ρ.coord s.name = some (.const .opaque s.params.length η)
  | .quotient s k => ∃ η, ρ.coord s.name = some (quotRole η k)
  | .inductive np types => BlockOK E ρ np types
  | .mutualDefs .. => True

/-- `E` is the environment of exactly the safe declarations of `ds`, in order. -/
structure Realizes {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ds : List Decl) : Prop where
  /-- Every declared name has its type; definitions unfold and theorems are proved. -/
  declared : ∀ d ∈ ds, d.safe = true → ∀ s ∈ d.sigs, Declared E ρ s d.value? d.isTheorem
  kinds : ∀ d ∈ ds, d.safe = true → KindOK E ρ d
  /-- Nothing else is there. After the seed, `E` has one entry per entry-adding declaration, … -/
  entryCount : ζ.length = 1 + (ds.filter Decl.addsEntry).length
  /-- … in the order declared, … -/
  preservesOrder : ∀ (i : Nat) (h : i < (ds.filter Decl.addsEntry).length),
    ∀ s ∈ ((ds.filter Decl.addsEntry)[i]).sigs, ∀ rc, ρ.coord s.name = some rc → rc.entryIndex = i + 1
  /-- … the only names with a role are the submitted names and the generated recursors, … -/
  allNamesAccountedFor : ∀ n rc, ρ.coord n = some rc →
    (∃ d ∈ ds, d.safe = true ∧ n ∈ d.sigs.map (·.name)) ∨
    (∃ ι, ∃ (η : Head ζ (.inductive ι)) (s : ι.SortIdx), rc = .recr η s)
  /-- … and every axiom of `E` is a declared axiom. -/
  axioms : ∀ {nl} (η : Head ζ (.const .axiom nl)),
    ∃ s, Decl.axiom s false ∈ ds ∧ ρ.coord s.name = some (.const .axiom nl η)
  /-- Unsafe and partial declarations are outside: their names have no role, so no reading mentions one. -/
  unsafeExcluded : ∀ d ∈ ds, d.safe = false → ∀ s ∈ d.sigs, ρ.coord s.name = none

end Leap.Statement
```

What each clause rests on in the model (m1a):

| Clause | From |
|---|---|
| `declared` | `RowsDenote.reads` at the row of each submitted name: the typed reading of its type, the typed head term, and by kind the value's typed reading and the unfolding (`ConstCheckEv`, `extendAxiom`, `extendDef`, `extendOpaque`, `extendQuot` in `theory/Model/Step.lean`; `block_wf` for a block's formers and constructors) |
| `kinds` | the role each extension lemma binds: `.const ck` by `extendAxiom`, `extendDef`, and `extendOpaque`, the quotient roles by `extendQuot`, the block's roles by `block_wf` with `RolesExtend` |
| `entryCount`, `preservesOrder` | each extension lemma adds exactly one entry, except a flagged declaration and the three later quotient members, which add none (m1a 5, 6.3, 6.4) |
| `allNamesAccountedFor` | `RowsDenote.dom`: a role exactly for the names of the safe rows, which are the submitted names and the recursor rows |
| `axioms` | `RowsDenote.axioms` |
| `unsafeExcluded` | `RowsDenote.dom` with the uniqueness of names over all rows, flagged ones included (`FreshName`, m1a 6.2) |

Three structural invariants tie a block declaration to its installed roles: a block's unsafe flags are uniform over its types and constructors (`check_ind_metadata` and `check_ctor_params` in `kernel/src/inductive.rs`), and `BlockOK` (`Statement/Realizes.lean`) binds the `k`-th auxiliary recursor name to the `k`-th auxiliary sort of the block and equates `allCtorArity` at each primary constructor to the submitted field count.

### 1.9 `settledDecls` and transcript helpers in full

```lean
namespace Leap.Statement

/-- The input targeted by a call (`none` for `newInput`, whose created `InputId` is its return). -/
def Call.targetInput : Call → Option InputId
  | .newInput _ => none
  | .mkStrName iid _ _ | .mkNumName iid _ _ | .level iid _ | .node iid _
  | .declare iid _ | .flush iid
  | .checkpoint iid | .commitCheckpoint iid _ | .rollbackCheckpoint iid _
  | .whnfUnder iid _ _ _ | .inferUnder iid _ _ _ | .defEqUnder iid _ _ _ _
  | .inspect iid _ | .viewOp iid _
  | .releaseCheckingMemory iid | .takeRelease iid => some iid

def Event.input (ev : Event) : InputId :=
  match ev.call, ev.ret with
  | .newInput _, iid => iid
  | c, _ => (c.targetInput).getD 0

def Event.IsOkRollback (ev : Event) : Prop :=
  ∃ iid tid, ev.call = .rollbackCheckpoint iid tid ∧ ev.ret = .Ok ()

/-- Event `ev` rolls back its input to the checkpoint created at index `j` of `tr`. -/
def Event.RollsBackTo (ev : Event) (tr : Transcript) (j : Nat) : Prop :=
  ∃ iid tid evCp,
    ev.call = .rollbackCheckpoint iid tid ∧ ev.ret = .Ok () ∧
    tr[j]? = some evCp ∧ evCp.call = .checkpoint iid ∧ evCp.ret = .Ok tid

/-- No `Ok` rollback on input `iid` occurred in `tr` at any index `k` with `i₀ ≤ k < i`. -/
def NoRollbackBetween (tr : Transcript) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ k ev, i₀ ≤ k → k < i → tr[k]? = some ev → ev.input = iid → ¬ ev.IsOkRollback

/-- Event at index `j` has not been followed by an `Ok` rollback on its input before index `i`. -/
def Event.SinceLastRollback (ev : Event) (tr : Transcript) (j i : Nat) : Prop :=
  NoRollbackBetween tr ev.input (j + 1) i

/-! ### Decoding raw ABI handle structures in a `HandleInterp` -/

def HandleInterp.readSig (m : HandleInterp) (s : Kernel.declaration.Signature) : Option Signature := do
  let name ← m.name s.«name»
  let params ← s.params.val.mapM m.name
  let type ← m.term s.ty
  pure { name, params, type }

def HandleInterp.readHints : Kernel.env.Hints → Hints
  | .Opaque => .opaque | .Abbrev => .abbrev | .Regular h => .regular h.val

def HandleInterp.readSafety : Kernel.declaration.Safety → Safety
  | .Safe => .safe | .Unsafe => .unsafe | .Partial => .partial

def HandleInterp.readQuotKind : Kernel.declaration.QuotientKind → QuotKind
  | .Type => .type | .Constructor => .ctor | .Lift => .lift | .Induction => .ind

def HandleInterp.readCtorDecl (m : HandleInterp) (c : Kernel.declaration.Constructor) : Option CtorDecl := do
  let sig ← m.readSig c.signature
  pure { sig, fields := c.fields.val, unsafeFlag := c.unsafe_ }

def HandleInterp.readIndDecl (m : HandleInterp) (ind : Kernel.declaration.Inductive) : Option IndDecl := do
  let sig ← m.readSig ind.signature
  let ctors ← ind.constructors.val.mapM m.readCtorDecl
  pure { sig, indices := ind.indices.val, ctors, unsafeFlag := ind.unsafe_ }

def HandleInterp.readMutualDef (m : HandleInterp) (md : Kernel.declaration.MutualDefinition) : Option MutualDef := do
  let sig ← m.readSig md.signature
  let value ← m.term md.value
  pure { sig, value, hints := HandleInterp.readHints md.hints }

def HandleInterp.readDecl (m : HandleInterp) : Kernel.declaration.Declaration → Option Decl
  | .Axiom s u => do pure (.axiom (← m.readSig s) u)
  | .Definition s v h sf => do
      pure (.definition (← m.readSig s) (← m.term v) (HandleInterp.readHints h) (HandleInterp.readSafety sf))
  | .Theorem s v => do pure (.theorem (← m.readSig s) (← m.term v))
  | .Opaque s v u => do pure (.opaque (← m.readSig s) (← m.term v) u)
  | .Inductive blk => do
      let types ← blk.types.val.mapM m.readIndDecl
      pure (.inductive blk.params.val types)
  | .Quotient s qk => do pure (.quotient (← m.readSig s) (HandleInterp.readQuotKind qk))
  | .MutualDefinitions defs sf => do
      let ds ← defs.val.mapM m.readMutualDef
      pure (.mutualDefs ds (HandleInterp.readSafety sf))

def HandleInterp.readRule (m : HandleInterp) (r : Kernel.env.Rule) : Option Rule := do
  pure { ctor := ← m.name r.ctor, nfields := r.nfields.val, rhs := ← m.term r.rhs }

def HandleInterp.readQuotStr (s : String) : Option QuotKind :=
  match s with
  | "type" => some .type | "ctor" => some .ctor | "lift" => some .lift | "ind" => some .ind
  | _ => none

def HandleInterp.readKind (m : HandleInterp) : Kernel.env.Kind → Option Kind
  | .Axiom => some .axiom
  | .Definition v h => do pure (.definition (← m.term v) (HandleInterp.readHints h))
  | .Opaque => some .opaque
  | .Inductive np ni ctors rec refl nst all res idx => do
      pure (.former np.val ni.val (← ctors.val.mapM m.name) rec refl nst.val
        (← all.val.mapM m.name) (← m.level res) (← m.level idx))
  | .Constructor ind np nf => do pure (.ctor (← m.name ind) np.val nf.val)
  | .Recursor np ni nMot nMin rules kFlag ind => do
      pure (.recursor np.val ni.val nMot.val nMin.val (← rules.val.mapM m.readRule) kFlag (← m.name ind))
  -- the kernel's row records the kind of a quotient member only: the family and the `Eq` name of the
  -- model's kind are placeholders here, and `RowMatchesEnv` does not read them
  | .Quot s => do pure (.quotient (← HandleInterp.readQuotStr s) .anonymous .anonymous)

def HandleInterp.readRow (m : HandleInterp) (d : Kernel.env.Decl) : Option Row := do
  pure {
    name := ← m.name d.«name»
    params := ← d.params.val.mapM m.name
    type := ← m.term d.ty
    kind := ← m.readKind d.kind
    unsafeFlag := d.unsafe_
    partialFlag := d.«partial»
  }

/-! ### The settled declaration pass (`settledDecls`) -/

/-- State of the transcript pass for one input: declarations seen so far (each paired with whether
a settling call has succeeded after it), plus the LIFO stack of checkpoint snapshots. -/
structure SettledState where
  decls : List (Decl × Bool)
  saved : List (TokenId × List (Decl × Bool))

def SettledState.empty : SettledState := ⟨[], []⟩

/-- All primary names submitted by a declaration (`Declaration::names`, `kernel/src/declaration.rs`). -/
def Decl.primaryNames (d : Decl) : List Name := d.sigs.map (·.name)

/-- One step of the transcript pass on event `i` for input `iid`. -/
def stepSettled (ms : Nat → InputId → HandleInterp) (iid : InputId)
    (i : Nat) (ev : Event) (st : SettledState) : SettledState :=
  if ev.call.targetInput ≠ some iid then st
  else match ev.call, ev.ret with
  | .declare _ raw, .Ok () =>
      match (ms i iid).readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => d'.primaryNames
          if d.primaryNames.all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .flush _, .Ok ()
  | .whnfUnder _ _ _ _, .Ok _
  | .inferUnder _ _ _ _, .Ok _
  | .defEqUnder _ _ _ _ _, .Ok _ =>
      { st with decls := st.decls.map fun (d, _) => (d, true) }
  | .checkpoint _, .Ok tid =>
      let settled := st.decls.map fun (d, _) => (d, true)
      { decls := settled, saved := (tid, settled) :: st.saved }
  | .commitCheckpoint _ tid, .Ok () =>
      let settled := st.decls.map fun (d, _) => (d, true)
      match st.saved with
      | (tid', _) :: rest => if tid' = tid then { decls := settled, saved := rest } else st
      | [] => st
  | .rollbackCheckpoint _ tid, .Ok () =>
      match st.saved with
      | (tid', snap) :: rest => if tid' = tid then { decls := snap, saved := rest } else st
      | [] => st
  | _, _ => st

def settledDeclsState (tr : Transcript) (ms : Nat → InputId → HandleInterp) (iid : InputId) : SettledState :=
  (tr.zipIdx).foldl (fun st (ev, i) => stepSettled ms iid i ev st) SettledState.empty

/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def settledDecls (tr : Transcript) (ms : Nat → InputId → HandleInterp) (iid : InputId) : List Decl :=
  ((settledDeclsState tr ms iid).decls.filter (·.2)).map (·.1)

end Leap.Statement
```

### 1.10 `QueryAnswerHolds` and `InspectAnswerHolds` in full

The query clause uses the tree-level peeling helpers (`Statement/AnswerHolds.lean`, `theory/Model/Query.lean`) over §1.7's `Reads` and `TypedReads`. The recursor-row inspection clause states the pre-conversion oriented RHS check directly on `Term` trees (no arena cells), matching `EndStatement/Realizes.lean` so that a recursor rule cannot be a trivial self-redex (`λ P M m => T.rec P M m T.mk`).

```lean
namespace Leap.Statement
open Metalean Metalean.Checker.Value

/-! ### Tree-level peeling and local-context helpers -/

/-- Peel `n` leading `lam` or `letE` binders (the local context of a query). -/
def peelBinders : Nat → Term → Option (List (Term ⊕ (Term × Term)) × Term)
  | 0,     t             => some ([], t)
  | n + 1, .lam d b      => (peelBinders n b).map fun (bs, body) => (.inl d :: bs, body)
  | n + 1, .letE ty v b  => (peelBinders n b).map fun (bs, body) => (.inr (ty, v) :: bs, body)
  | _ + 1, _             => none

def peelPis : Nat → Term → Option (List Term × Term)
  | 0,     t        => some ([], t)
  | n + 1, .pi d b  => (peelPis n b).map fun (ds, body) => (d :: ds, body)
  | _ + 1, _        => none

def peelLams : Nat → Term → Option (List Term × Term)
  | 0,     t         => some ([], t)
  | n + 1, .lam d b  => (peelLams n b).map fun (ds, body) => (d :: ds, body)
  | _ + 1, _         => none

def Term.appSpine : Term → Term × List Term
  | .app f a => let (hd, args) := f.appSpine; (hd, args ++ [a])
  | t        => (t, [])

/-- Sequential reading of `n` peeled `lam`/`letE` binders into `Ξ : LocalContext ζ ps.length n m`. -/
inductive PeelTeleReads {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ps : List Name) :
    {n m : Nat} → List (Term ⊕ (Term × Term)) → LocalContext ζ ps.length n m → Prop
  | nil : PeelTeleReads E ρ ps [] .nil
  | snocVar {n m bs Ξ d d'} :
      PeelTeleReads E ρ ps bs Ξ →
      Reads E ρ ps Ξ d d' →
      PeelTeleReads E ρ ps (bs ++ [.inl d]) (Ξ.snocVar (n := n) (m := m) d')
  | snocLet {n m bs Ξ ty ty' v v'} :
      PeelTeleReads E ρ ps bs Ξ →
      Reads E ρ ps Ξ ty ty' →
      Reads E ρ ps Ξ v v' →
      PeelTeleReads E ρ ps (bs ++ [.inr (ty, v)]) (Ξ.snocLet (n := n) (m := m) ty' v')

/-- Every binder of `Ξ` is well formed in `E` under `Ξ.letSubst`. -/
inductive LocalContextWF {ζ : Sigs} (E : Env ζ) {ℓ : Nat} : {n m : Nat} → LocalContext ζ ℓ n m → Prop
  | nil : LocalContextWF E .nil
  | snocVar {n m} {Ξ : LocalContext ζ ℓ n m} {d u} :
      LocalContextWF E Ξ → (E[Ξ.toCtx] ⊢ d.subst Ξ.letSubst : .sort u) → LocalContextWF E (Ξ.snocVar d)
  | snocLet {n m} {Ξ : LocalContext ζ ℓ n m} {ty v u} :
      LocalContextWF E Ξ → (E[Ξ.toCtx] ⊢ ty.subst Ξ.letSubst : .sort u) →
      (E[Ξ.toCtx] ⊢ v.subst Ξ.letSubst : ty.subst Ξ.letSubst) → LocalContextWF E (Ξ.snocLet ty v)

/-- The `n` outer binder domains returned by `inferUnder`/`whnfUnder` read as types convertible
to the domains of `Ξ`. -/
inductive ReturnedDomainsMatch {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ps : List Name) :
    {n m : Nat} → LocalContext ζ ps.length n m → List Term → Prop
  | nil : ReturnedDomainsMatch E ρ ps .nil []
  | snocVar {n m} {Ξ : LocalContext ζ ps.length n m} {d doms dom D u} :
      ReturnedDomainsMatch E ρ ps Ξ doms →
      TypedReads E ρ ps Ξ dom D (.sort u) →
      (E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ d.subst Ξ.letSubst : .sort u) →
      ReturnedDomainsMatch E ρ ps (Ξ.snocVar d) (doms ++ [dom])
  | snocLet {n m} {Ξ : LocalContext ζ ps.length n m} {ty v doms dom D u} :
      ReturnedDomainsMatch E ρ ps Ξ doms →
      TypedReads E ρ ps Ξ dom D (.sort u) →
      (E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ ty.subst Ξ.letSubst : .sort u) →
      ReturnedDomainsMatch E ρ ps (Ξ.snocLet ty v) (doms ++ [dom])

/-! ### Oriented recursor rule RHS and row-inspection specification -/

/-- Global 0-based minor index of constructor `(idx, c)` across primary then auxiliary sorts. -/
def globalMinorIdx {ι : IndSig} (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) : Nat :=
  match idx with
  | .inl s => (Fin.encodeSigma ι.nctors ⟨s, c⟩).val
  | .inr a => Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val

/-- Pre-conversion oriented recursor rule RHS on `Term` trees:
`λ P M m f, m_{mi} f (λ x : Δ_1, r_{t_1}.{psRec} P M m k_1(x) (f_{h_1} x)) …`
Defeats a self-redex rule (`λ P M m => T.rec P M m T.mk`) directly on syntax. -/
def RecursorRuleRhs {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (decor : IndBlockDecor E η)
    (psRec : List Name) (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) (rhs : Term) : Prop :=
  let nMotives := ι.nsorts + ι.nnested
  let nMinors := Fin.sum ι.nctors + Fin.sum ι.auxNctors
  let arity := ι.allCtorArity idx c
  let nIhs := ι.allCtorNIhs idx c
  let nBinders := ι.nparams + nMotives + nMinors + arity
  let minorDeBruijn := arity + (nMinors - 1 - globalMinorIdx idx c)
  ∃ outerDoms body,
    peelLams nBinders rhs = some (outerDoms, body) ∧
    let (hd, args) := body.appSpine
    hd = .bound minorDeBruijn ∧
    args.length = arity + nIhs ∧
    (∀ k : Fin arity, args[k.val]? = some (.bound (arity - 1 - k.val))) ∧
    (∀ q : Fin nIhs,
      let coreIdx := publicIhCoreIdx decor idx c q
      let ihArity := ι.allCtorIhArity idx c coreIdx
      let target := ι.allCtorIhTarget idx c coreIdx
      let pubFieldIdx := ((decor.ctorPerm idx c).toLean (ι.allCtorIhFieldPos idx c coreIdx)).val
      ∃ ihNode ihDoms ihBody recName,
        args[arity + q.val]? = some ihNode ∧
        peelLams ihArity ihNode = some (ihDoms, ihBody) ∧
        ρ.coord recName = some (.recr η target) ∧
        let (rHd, rArgs) := ihBody.appSpine
        rHd = .const recName (psRec.map .param) ∧
        rArgs.length = ι.nparams + nMotives + nMinors + ι.allNindices target + 1 ∧
        (∀ b : Fin (ι.nparams + nMotives + nMinors),
          rArgs[b.val]? = some (.bound (ihArity + arity + (ι.nparams + nMotives + nMinors - 1 - b.val)))) ∧
        ∃ majNode,
          rArgs[ι.nparams + nMotives + nMinors + ι.allNindices target]? = some majNode ∧
          majNode.appSpine =
            (.bound (ihArity + (arity - 1 - pubFieldIdx)),
             (List.finRange ihArity).map fun x => .bound (ihArity - 1 - x.val)))

/-- An inspected safe row `row` matches what the calculus defines for its role `rc` in `E`. -/
def RowMatchesEnv {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (row : Row) (rc : RoleCoord (ζ := ζ)) : Prop :=
  row.unsafeFlag = false ∧ row.partialFlag = false ∧
  ∃ (_ : row.params.Nodup) (A h : Expr ζ row.params.length 0) (u : Level row.params.length),
    TypedReads E ρ row.params .nil row.type A (.sort u) ∧
    ρ.head row.name (ownLevels row.params.length) = some h ∧
    (E[.nil] ⊢ h : A) ∧
    match row.kind with
    | .axiom => ∃ η, rc = .const .axiom row.params.length η
    | .definition val _ =>
        ∃ η v, rc = .const .def row.params.length η ∧
          TypedReads E ρ row.params .nil val v A ∧ (E[.nil] ⊢ h ≡ v : A)
    | .opaque =>
        ∃ η, rc = .const .opaque row.params.length η
    | .former np ni ctors _ _ nst all _ _ =>
        ∃ ι (η : Head ζ (.inductive ι)) s,
          rc = .ind η s ∧ row.params.length = ι.nlevels ∧
          np = ι.nparams ∧ ni = ι.nindices s ∧ nst = ι.nnested ∧
          ∃ hc : ctors.length = ι.nctors s,
            (∀ c : Fin ctors.length, ρ.coord ctors[c] = some (.ctor η s (c.cast hc))) ∧
          ∃ ha : all.length = ι.nsorts,
            (∀ s' : Fin all.length, ρ.coord all[s'] = some (.ind η (s'.cast ha)))
    | .ctor indName np nf =>
        ∃ ι (η : Head ζ (.inductive ι)) s c,
          rc = .ctor η s c ∧ ρ.coord indName = some (.ind η s) ∧
          row.params.length = ι.nlevels ∧ np = ι.nparams ∧ nf = ι.allCtorArity (.inl s) c
    | .recursor np ni nMot nMin rules _ _ =>
        ∃ ι (η : Head ζ (.inductive ι)) (idx : ι.SortIdx) (decor : IndBlockDecor E η)
          (hps : row.params.length = if decor.onlyProp then ι.nlevels else ι.nlevels + 1),
          rc = .recr η idx ∧ ρ.indDecor η = some decor ∧
          np = ι.nparams ∧ ni = ι.allNindices idx ∧
          nMot = ι.nsorts + ι.nnested ∧
          nMin = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
          let ls : Fin ι.nlevels → Level row.params.length := fun j =>
            if hop : decor.onlyProp then .param ⟨j.val, by omega⟩
            else .param ⟨j.val + 1, by omega⟩
          let l : Level row.params.length :=
            if hop : decor.onlyProp then .zero else .param ⟨0, by omega⟩
          (E[.nil] ⊢ A ≡ (recrHeadSpecWithPerm E η idx ls l decor).type : .sort u) ∧
          ∃ hr : rules.length = ι.allNctors idx,
            ∀ c : Fin rules.length,
              let rule := rules[c]
              let c' : Fin (ι.allNctors idx) := c.cast hr
              rule.nfields = ι.allCtorArity idx c' ∧
              (match idx with
               | .inl s => ρ.coord rule.ctor = some (.ctor η s c')
               | .inr a =>
                   let aux := (E.get η).block.auxSorts a
                   ρ.coord rule.ctor = some (.ctor aux.head aux.sort (c'.cast aux.nctors_eq.symm))) ∧
              RecursorRuleRhs ρ η decor row.params idx c' rule.rhs ∧
              ∃ rhsExpr,
                TypedReads E ρ row.params .nil rule.rhs rhsExpr
                  (publicRuleRedexPiType E η ls l decor idx c') ∧
                (E[publicRuleRedexCtx E η ls l decor idx c'] ⊢
                  rhsExpr.wkClosed.apps (fun v => .var v) ≡
                    publicRuleSaturatedRedex E η ls l decor idx c' :
                  publicRuleRedexRet E η ls decor idx c')
    | .quotient qk _ _ => ∃ η, rc = quotRole η qk

/-- What a normally returning query establishes at its own post-state `(E, ρ)` and handle interpretation `m`. -/
def QueryAnswerHolds {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (m : HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inferUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM m.name = some ps ∧ m.term e = some eTree ∧ m.term res = some resTree ∧
        ps.Nodup ∧
        ∀ bs body, peelBinders n.val eTree = some (bs, body) →
        ∀ mCtx (Ξ : LocalContext ζ ps.length n.val mCtx),
          PeelTeleReads E ρ ps bs Ξ → LocalContextWF E Ξ →
          ∃ piDoms resBody (e' T : Expr ζ ps.length n.val) (uT : Level ps.length),
            peelPis n.val resTree = some (piDoms, resBody) ∧
            ReturnedDomainsMatch E ρ ps Ξ piDoms ∧
            TypedReads E ρ ps Ξ resBody T (.sort uT) ∧
            TypedReads E ρ ps Ξ body e' (T.subst Ξ.letSubst) ∧
            (E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
            (E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst : T.subst Ξ.letSubst)
  | .whnfUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM m.name = some ps ∧ m.term e = some eTree ∧ m.term res = some resTree ∧
        ps.Nodup ∧
        ∀ bs body, peelBinders n.val eTree = some (bs, body) →
        ∀ mCtx (Ξ : LocalContext ζ ps.length n.val mCtx),
          PeelTeleReads E ρ ps bs Ξ → LocalContextWF E Ξ →
          ∀ (e' : Expr ζ ps.length n.val) (T : Expr ζ ps.length mCtx),
            Reads E ρ ps Ξ body e' → (E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst : T) →
            ∃ lamDoms resBody (w : Expr ζ ps.length n.val),
              peelLams n.val resTree = some (lamDoms, resBody) ∧
              ReturnedDomainsMatch E ρ ps Ξ lamDoms ∧
              TypedReads E ρ ps Ξ resBody w T ∧
              (E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T)
  | .defEqUnder _ rawPs a b n, .Ok true =>
      ∃ ps aTree bTree,
        rawPs.mapM m.name = some ps ∧ m.term a = some aTree ∧ m.term b = some bTree ∧
        ps.Nodup ∧
        ∀ bs₁ body₁ bs₂ body₂,
          peelBinders n.val aTree = some (bs₁, body₁) →
          peelBinders n.val bTree = some (bs₂, body₂) →
          ∀ mCtx (Ξ : LocalContext ζ ps.length n.val mCtx),
            PeelTeleReads E ρ ps bs₁ Ξ → LocalContextWF E Ξ →
            ∀ (e₁ e₂ : Expr ζ ps.length n.val) (T : Expr ζ ps.length mCtx),
              Reads E ρ ps Ξ body₁ e₁ → Reads E ρ ps Ξ body₂ e₂ →
              (E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
              (E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
              (E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T)
  | _, _ => True

/-- What a normally returning row inspection establishes in `(E, ρ)` at handle interpretation `m` and
settled declarations `ds`. -/
def InspectAnswerHolds {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ds : List Decl)
    (m : HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inspect _ (.getDecl rawName), .Ok rawRow =>
      ∃ nm row,
        m.name rawName = some nm ∧ m.readRow rawRow = some row ∧ row.name = nm ∧
        (∀ rc, ρ.coord nm = some rc → RowMatchesEnv E ρ row rc) ∧
        ((∃ d ∈ ds, d.safe = false ∧ nm ∈ d.primaryNames) →
          row.unsafeFlag = true ∨ row.partialFlag = true)
  | _, _ => True

end Leap.Statement
```

*(Note on `QueryAnswerHolds` and `InspectAnswerHolds` in `kernel_sound` §1.4: queries are evaluated at `(E (j + 1), ρ (j + 1))` because a query flushes first and its checking environment is `logical` of the settled entries at `j + 1`; row inspections pass `settledDecls (tr.take i) ms iid` as `ds` and `j` to `ev.SinceLastRollback tr j i`, because `getDecl` can succeed on a pending declaration before `flush` or on a flagged declaration outside `E`, so `RowMatchesEnv` is guarded by `ρ.coord nm = some rc` — settled safe names and their generated recursors — while settled flagged names are required to report `unsafeFlag ∨ partialFlag = true`.)*

### 1.11 `DependencyClosed`, `StandardAxioms` and `Consistent` in full

```lean
namespace Leap.Statement

/-- The names a tree mentions: its constants and the structures it projects from. -/
def Term.mentions : Term → List Name
  | .const n _ => [n]
  | .proj owner _ s => owner :: s.mentions
  | .app f a => f.mentions ++ a.mentions
  | .lam d b | .pi d b => d.mentions ++ b.mentions
  | .letE t v b => t.mentions ++ v.mentions ++ b.mentions
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => []

/-- The names a declaration mentions, in its types and its values. A theorem's proof counts: a
theorem proved from an axiom depends on it. -/
def Decl.mentions : Decl → List Name
  | .axiom s _ | .quotient s _ => s.type.mentions
  | .definition s v _ _ | .theorem s v | .opaque s v _ => s.type.mentions ++ v.mentions
  | .inductive _ types =>
      types.flatMap fun t => t.sig.type.mentions ++ t.ctors.flatMap (·.sig.type.mentions)
  | .mutualDefs defs _ => defs.flatMap fun m => m.sig.type.mentions ++ m.value.mentions

/-- `d` can generate recursor name `n` (`T.rec` for a type `T` of `d`, or `T₀.rec_k` under the
first type for a block with nested occurrences). -/
def Decl.declaresRec (d : Decl) (n : Name) : Prop :=
  match d with
  | .inductive _ types =>
      (∃ t ∈ types, n = .str t.sig.name "rec") ∨
      (∃ t₀ k, types.head? = some t₀ ∧ 1 ≤ k ∧ n = .str t₀.sig.name s!"rec_{k}")
  | _ => False

/-- The names the kernel reads by spelling, without a mention in the term: the types behind numeric and
string literals and the names its conversion treats specially (`synthetic::SPELLINGS`). -/
def spelledNames : List Name :=
  [`And, `Bool, `Bool.false, `Bool.true, `Char, `Char.ofNat, `Eq, `Iff, `List, `List.cons, `List.nil,
   `Nat, `Nat.succ, `Nat.zero, `Nonempty, `Quot, `Quot.mk, `String, `String.ofList, `True, `autoParam,
   `eagerReduce, `optParam, `outParam, `semiOutParam]

/-- `ds'` is a part of `ds` closed under dependency: for every name `n` a safe declaration of `ds'`
mentions, any declaration of `ds` that explicitly submits `n` is in `ds'` (ruling out omitting an
explicit `Foo.rec_k` in favour of an unrelated inductive `Foo`), and `n` is either explicitly
submitted or a generated recursor of an inductive block in `ds'`; and `ds'` has every declaration
of `ds` that declares a spelled name. -/
def DependencyClosed (ds ds' : List Decl) : Prop :=
  (∀ d ∈ ds', d.safe = true → ∀ n ∈ d.mentions,
    (∀ d₀ ∈ ds, n ∈ d₀.sigs.map (·.name) → d₀ ∈ ds') ∧
    ((∃ d₀ ∈ ds', n ∈ d₀.sigs.map (·.name)) ∨ ∃ d₀ ∈ ds', d₀.declaresRec n)) ∧
  (∀ d ∈ ds, (∃ n ∈ d.sigs.map (·.name), n ∈ spelledNames) → d ∈ ds')

def cTerm (n : Name) (us : List ULevel) : Term := .const n us
def app2 (f a b : Term) : Term := .app (.app f a) b
def app3 (f a b d : Term) : Term := .app (app2 f a b) d
def propTerm : Term := .sort .zero

/-- `propext : Π (a b : Prop), Iff a b → Eq.{1} Prop a b`. -/
def propextType : Term :=
  .pi propTerm (.pi propTerm (.pi (app2 (cTerm `Iff []) (.bound 1) (.bound 0))
    (app3 (cTerm `Eq [.succ .zero]) propTerm (.bound 2) (.bound 1))))

/-- `Classical.choice.{u} : Π (α : Sort u), Nonempty.{u} α → α`. -/
def choiceType (u : Name) : Term :=
  .pi (.sort (.param u)) (.pi (.app (cTerm `Nonempty [.param u]) (.bound 0)) (.bound 1))

/-- `Quot.sound.{u} : Π (α : Sort u) (r : α → α → Prop) (x y : α), r x y →
Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r x) (Quot.mk.{u} α r y)`. -/
def quotSoundType (u : Name) : Term :=
  let U := [ULevel.param u]
  .pi (.sort (.param u))                                    -- α
    (.pi (.pi (.bound 0) (.pi (.bound 1) propTerm))         -- r : α → α → Prop
      (.pi (.bound 1)                                       -- x : α
        (.pi (.bound 2)                                     -- y : α
          (.pi (app2 (.bound 2) (.bound 1) (.bound 0))      -- r x y
            (app3 (cTerm `Eq U)
              (app2 (cTerm `Quot U) (.bound 4) (.bound 3))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 2))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 1)))))))

/-- Every safe axiom is one of the three standard ones, at its standard statement. -/
def StandardAxioms (ds : List Decl) : Prop :=
  ∀ s, Decl.axiom s false ∈ ds →
    (s.name = `propext ∧ s.params = [] ∧ s.type = propextType) ∨
    (∃ u, s.name = `Classical.choice ∧ s.params = [u] ∧ s.type = choiceType u) ∨
    (∃ u, s.name = `Quot.sound ∧ s.params = [u] ∧ s.type = quotSoundType u)

/-- No closed term has type `∀ P : Prop, P` (`Expr.falseTy`, `Metalean/SetSemantics/Soundness.lean`,
strictly stronger than `Env.Con` which only asks that some closed type be uninhabited). -/
def Consistent {ζ : Sigs} (E : Env ζ) : Prop :=
  ¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : .falseTy

/-- A Metalean environment together with its signature and name-role mapping. -/
structure InterpretedEnv where
  sigs : Sigs
  env : Env sigs
  roles : Roles env

/-- Every dependency-closed part of `ds` (under `closed`) whose safe axioms are standard is
realized by some well-formed, consistent environment. -/
def SubenvConsistent (closed : List Decl → List Decl → Prop) (ds : List Decl) : Prop :=
  ∀ ds', ds'.Sublist ds → closed ds ds' → StandardAxioms ds' →
    ∃ e : InterpretedEnv, EnvWF e.env ∧ Realizes e.env e.roles ds' ∧ Consistent e.env

end Leap.Statement
```

The three trees are the ones the kernel's reserved-name check builds for these names (`kernel/src/builtins.rs`), so a declaration of one of the three names that the kernel accepted has exactly this type. The condition on the type in `StandardAxioms` then only excludes other axioms.

`spelledNames` follows the kernel's tracked display-name list (`kernel/src/synthetic.rs`). A part that omits a spelled declaration is outside the clause: the entry for `Quot`, for example, needs `Eq`, which the type of `Quot` does not mention.

### 1.12 The consistency theorems

Two whole-list consistency and set-model theorems sit beside the soundness theorems: `Leap.Statement.kernel_consistent` (`Layered/Theorem.lean`, using `ConsistentTranscript` and `HasSetModel` in `Statement/Soundness.lean`) for a single session, and `Leap.Statement.MultiProcess.kernel_consistent` (`Layered/MultiProcessTheorem.lean`, using `ConsistentFamily` in `Statement/MultiProcessSoundness.lean`) for a wired family of processes. Both quantify over the whole accepted list under `StandardAxioms`, without a sub-list or `DependencyClosed` hypothesis.

In a single session, `kernel_consistent` takes no `StdLibAndImagePremises` premise because `Runs b tr` already carries the extracted image together with a well-behaved host and caller.

At every prefix of the run and on every input, if every safe axiom accepted there is one of the three standard axioms (`propext`, `Quot.sound`, `Classical.choice` at their standard statements), then the accepted declarations are realized by a well-formed environment that has no closed term of type `∀ P : Prop, P` (`Consistent`) and admits a Metalean set-theoretic model (`HasSetModel`, relative to Metalean's inaccessible-cardinal axiom `Cardinal.exists_inaccessibles`) in which every derivable closed typing and definitional-equality judgment holds at every ground level instantiation:

```lean
def HasSetModel {ζ : Sigs} (E : Env ζ) : Prop :=
  ∃ m : Env.Model.{0} E,
    ∀ {ℓ : Nat} {e₁ e₂ T : Expr ζ ℓ 0}, E[.nil] ⊢ e₁ ≡ e₂ : T →
      ∀ ls : Fin ℓ → Level 0,
        m.atoms[![]]⟦e₁{ls}⟧ = m.atoms[![]]⟦e₂{ls}⟧ ∧
        m.atoms[![]]⟦e₁{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧

def ConsistentTranscript (tr : Transcript) : Prop :=
  ∃ ms, ValidHandleInterp tr ms ∧
    ∀ (i : Nat), i ≤ tr.length → ∀ (iid : InputId),
      let ds := settledDecls (tr.take i) ms iid
      StandardAxioms ds →
      ∃ e : InterpretedEnv,
        EnvWF e.env ∧ Realizes e.env e.roles ds ∧ Consistent e.env ∧ HasSetModel e.env

theorem kernel_consistent (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr
```

For a wired family of processes, `Leap.Statement.MultiProcess.kernel_consistent` keeps `StdLibAndImagePremises b` because its proof uses the standard-library laws. Its conclusion is a disjunction: either two distinct committed sections of `F` share a BLAKE3 hash, or every process satisfies the same per-prefix consistency and set-model clause on every input:

```lean
def ConsistentFamily (F : List Transcript) (W : ArtifactProvenance F) : Prop :=
  HasBlake3Collision F ∨
  ∃ (ms : Nat → Nat → InputId → HandleInterp) (importRen : Model.EventPos → Model.Renaming),
    ValidFamilyInterp F W ms ∧
    ∀ (k : Nat) (tr : Transcript), F[k]? = some tr →
      ∀ (i : Nat), i ≤ tr.length → ∀ (iid : InputId),
        let ds := settledDecls F W ms importRen k i iid
        StandardAxioms ds →
        ∃ e : InterpretedEnv,
          Metalean.EnvWF e.env ∧ Realizes e.env e.roles ds ∧ Consistent e.env ∧ HasSetModel e.env

theorem kernel_consistent (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List Transcript) (W : ArtifactProvenance F),
      (∀ (k : Nat) tr, F[k]? = some tr → Runs b (UsedSnapshotWrite W k) tr) → ConsistentFamily F W
```

These theorems do not follow by instantiating clause 4 of `kernel_sound` on the whole list, because `Realizes` does not make the whole accepted list satisfy `DependencyClosed` (and `SubenvConsistent` exports `Consistent`, not `HasSetModel`). Instead, they are proved beside `kernel_sound` from the same simulation invariants (`consistent_of_whole` in `Statement/ConsistencyBridge.lean`, assembled as `Layered.Stateful.kernel_consistent_assembled` and `Layered.Stateful.kernel_consistent_multi_process_assembled`).

They inherit the end theorems' trusted base (the host and caller rules, the end walk's axioms including `Cardinal.exists_inaccessibles`, and extraction and compilation outside the proof, plus `StdLibAndImagePremises` for the multi-process theorem), while non-vacuity remains the first conjunct of `kernel_sound`.

Both are pinned by `check-statement-files.py` (239 reviewed declarations across the 14 statement files), exported via `#audit_export` (`audit/ReleaseAudit/Statement.lean` and `audit/ReleaseAudit/DagStatement.lean`), and walked as roots by `scripts/end_walk.lean`. Keep them distinct from the model-layer claim `Layered.Check.kernel_consistent` (`audit/ReleaseAudit/Claims.lean`).

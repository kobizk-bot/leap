# Milestone 1c, nested support: three layout clauses

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The proof is in `theory/Model/Inductive/Layout.lean`. The excerpts below describe its construction. Lean is cited on `origin/model-m1c` at `147c5d8b94` (`theory/Model/Inductive/Layout.lean`), the kernel at `fd7185ea7f` (the `kernel/` tree of `origin/main` `5871502385`).

All three are part of `BlockLayoutPos`, so each is an obligation of milestone 3 and each is carried by `blockLayoutPos_hosts`. None looks up a row outside the declaration's cone.

## 1. Groups are whole

`GroupPartition.entriesOK` (`Layout.lean:243-249`) says that the entries of one group share a container block, levels and parameters. A finer partition satisfies it, and the rank argument needs the group of least position to hold an entry for every sibling sort. `GroupPartition` gains three fields:

```lean
  /-- An entry's container is the sibling at its own sort. -/
  occ : ∀ a : Fin reg.length,
    (groupSibs (groupOf a))[reg[a].key.containerSort]? = some reg[a].key.containerOcc
  /-- Entries with one container block, one level list and one parameter list are one group. -/
  whole : ∀ a₁ a₂ : Fin reg.length,
    groupSibs (groupOf a₁) = groupSibs (groupOf a₂) →
    reg[a₁].key.rawLevels = reg[a₂].key.rawLevels →
    reg[a₁].key.abstractedParams = reg[a₂].key.abstractedParams →
    groupOf a₁ = groupOf a₂
  /-- A group has an entry for every sibling of its container. -/
  complete : ∀ (g : Fin ngroups) (s : Fin (groupSibs g).length),
    ∃ a : Fin reg.length, groupOf a = g ∧ reg[a].key.containerSort = s.val
```

*What milestone 3 proves.* The kernel's groups are the allocation batches of `replace_uncached`: a new key allocates one auxiliary per member of the container's block at the same levels and parameters (`SiblingsAt`, `SessionTheory/DiscoverRun.lean:245-254`, is the model of that batch). *Transport to a host:* the three fields mention the registry and the partition only.

## 2. The zero check's template is the container's own block

`ZeroCheckNestedOK` (`Layout.lean:292-342`) quantifies, for each group, a template run `(tContainers, tSeeds, tOutss, tReg, tParams, tLevels)` and constrains the positions through it. Nothing ties the template to the group's container: with all six empty, `ContainerCatalogueT rows₀ sibs [] []` holds, `ReplaceQueueAt … [] [] []` is `.done`, the family map has empty domain, and the last clause is guarded by `tOutss[tIdx]?.bind (·[c]?) = some tCt`, which never holds. So the clause as written constrains nothing. Inside `∀ g : Fin gp.ngroups, ∃ tContainers tSeeds tOutss tReg tParams tLevels,` and before `ContainerCatalogueT`, add:

```lean
        tSeeds.length = (gp.groupSibs g).length ∧
        (∀ s : Fin (gp.groupSibs g).length,
          ∃ rf ∈ rows₀, rf.name = (gp.groupSibs g)[s] ∧ rf.params = tLevels ∧
            rf.unsafeFlag = false ∧ rf.partialFlag = false ∧
            ∃ ni cs rec refl res idx,
              rf.kind = .former tParams ni cs rec refl (gp.groupNested g) (gp.groupSibs g) res idx ∧
              List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
                ∃ rc ∈ rows₀, rc.name = cn ∧ rc.params = tLevels ∧
                  rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
                  ∃ nf, rc.kind = .ctor (gp.groupSibs g)[s] tParams nf ∧
                  (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
                cs (tSeeds[s.val]'(by omega))) ∧
```

This is the clause `BlockLayoutPos` has for the block's own seeds (`Layout.lean:374-377`), read off the container's rows.

*The template's catalogue needs no clause.* The last conjunct of `ContainerCatalogueT` (`Layout.lean:128-131`) says that a name mentioned in the seeds or in a listed container's constructors, and neither a sibling nor listed, is a row that is not a former. So every former the template run can meet is listed, with the entry its rows determine.

*What milestone 3 proves.* `check_zero_rank_inner` (`inductive.rs:2519`) builds its template from the stored constructor types of the group's container block, read from the environment. *Transport to a host:* the rows named are the container's former and constructor rows, which are in the cone because the cone is closed under `Row.refs` (`Model/Host.lean:66-95`).

## 3. A literal's expansion reads no primary

`Term.UniformOccs` (`Layout.lean:205-226`) accepts every literal. A literal is read through the rows of its support names: `Roles.litN` reads `Nat.zero` and `Nat.succ`, and `Roles.litS` reads `String.ofList`, `List.nil`, `List.cons`, `Char`, `Char.ofNat` and those two, each at fixed levels and applied to nothing (`Model/Reads.lean:66-97`). If the block declares a type under one of these names, the literal's reading mentions that primary without its universe parameters and parameters, which is the occurrence the predicate exists to exclude, and N2's lemma is false for it: none of the seven string/char/list names is reserved (`Model/Reserved.lean:69-77`), and `BlockLayoutPos` does not assume `ReservedOK`, so nothing gives the others their usual types. The two rules gain a premise:

```lean
  | natLit {d k} : (∀ n ∈ natLiteralNames, n ∉ primaryNames) →
      UniformOccs primaryNames ps np d (.natLit k)
  | strLit {d s} : (∀ n ∈ stringLiteralNames, n ∉ primaryNames) →
      UniformOccs primaryNames ps np d (.strLit s)
```

`natLiteralNames` and `stringLiteralNames` are `SessionTheory/DiscoverRun.lean:395-399`. With the premise, every head a literal's reading uses is a head of the predecessor, so the literal cases of `uniformOccs_primMap_selfUniformNoRec` ([metalean-uniform.md](metalean-uniform.md)) are `of_selfUniform`.

*What milestone 3 proves.* `uniform` refuses a natural-number or string literal when one of the literal's support names is a name of the block (`literal_has_occ`, `inductive.rs:205-214`, called at `:371-376`), over the same two lists (`term.rs:70-72`). *Transport to a host:* the ten names are in `fixedNames` (`Model/Host.lean:27-35`), which a renaming fixes, so the premise is carried by the renaming's injectivity.

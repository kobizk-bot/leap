# Elaborator sensitivity

How much of Mathlib depends on the exact behavior of Lean's elaborator, rather than on the meaning of its tactics: an estimate of what a Mathlib fork costs when it moves to a different elaborator. Scripts and data are in [elaborator-sensitivity/](elaborator-sensitivity).

## Method

Lean 4.35 exposes several heuristics of unification and instance search as `backward.*` options, each restoring the behavior from before an upstream change. Each option was flipped from its default and 96 random Mathlib files ([files.txt](elaborator-sensitivity/files.txt), Mathlib at `56a005855e` with its lakefile options) were re-elaborated against built imports ([run.sh](elaborator-sensitivity/run.sh)). A file counts as broken when it reports an error; all 96 elaborate without errors at the defaults.

## Result

| option flipped | what it restores | files broken |
| --- | --- | ---: |
| `backward.isDefEq.implicitBump` | no transparency bump for implicit arguments in unification | 13 |
| `backward.synthInstance.canonInstances` | no use of canonical instances during instance search | 2 |
| `backward.isDefEq.respectTransparency` | transparency bumps to `.default` in unification | 1 |
| `backward.whnf.reducibleClassField` | no special unfolding of reducible class fields | 1 |
| `backward.isDefEq.lazyProjDelta` | no lazy delta for projection constraints in unification | 0 |
| `backward.isDefEq.lazyWhnfCore` | default transparency for projection constraints | 0 |
| `backward.isDefEq.respectTransparency.instanceSearchTypes` | no type check on instance metavariable assignments | 0 |
| `backward.dsimp.instances` | `dsimp` and `simp` simplify instance terms | 0 |

15 of the 96 files (16%) break under at least one option. Category theory is hit hardest: 6 of its 10 files break, against 9 of the other 86.

## Reading

Changing one unification rule breaks one Mathlib file in seven. A different elaborator changes many such rules at once, so a fork of Mathlib cannot keep its mathematical content unchanged and rewrite only the metaprograms: a substantial share of proofs needs repair as well, concentrated where proofs rely on unfolding definitions, such as category theory and the algebraic hierarchy.

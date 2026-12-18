# Policies

How leap is versioned, branched and kept compatible with Lean, and why.

## Versions and releases

A release tag is `<lean version>-<major>.<minor>`: the Lean version leap builds, then leap's own version, e.g. `4.36-0.9` for leap 0.9 building Lean 4.36. There are no patch releases: a fix ships as the next minor version, e.g. `4.36-0.10` after `4.36-0.9`.

When a new release goes out, it will support at least one (the current latest) Lean version, plus optionally some older Lean versions that we still support with ongoing improvements. All the Lean versions that take part in such a leap release get the same leap version.

## Branches

`main` builds the newest released Lean version. When `main` moves to a new Lean version, the previous one continues on a `lean-X.Y` branch. The next Lean version is being prepared on the `next` branch before its release; it tracks upstream Lean developments and adapts to them quickly.

We maintain an [explicit list of old-version branches](release/old-branches.txt) that still receive `main`'s general improvements by merging them in. Typically that list will have length 0, 1 or 2.

Improvements and speed/memory optimizations target `main`, and `next` keeps merging them. Regular large-scale speed, memory and coverage regression tests monitor both `main` and `next`. For older version branches, we run only coverage regression tests, and only when such a branch changes.

The only changes that specifically target old-version branches are when they need critical correctness fixes. That means, even as an old-version branch merges `main`, we don't validate that the speed improvements that helped main also help that old-version branch.

The verified kernel on `main` supports the Lean versions of `main` and the listed old-version branches, with a switch for each kernel rule that differs between them, set by each release. `next` carries its Lean version's kernel changes on top of `main`'s kernel until it becomes `main`. When an old-version branch leaves the list, it keeps its own kernel from then on, and `main`'s kernel drops the switches only that version needed.

## Compatibility

leap matches stock Lean's observable behaviour: results, errors and messages, names and types. It doesn't match Lean's internal details, such as the unique IDs of free variables, metavariables and universe names, auxiliary declaration numbering, private name mangling and the shapes of proof terms, unless a difference breaks building a project.

leap ports a Lean component whole, from Lean's source: every branch, option and error path, with no special cases that only make one test pass. A shortcut for one piece of Lean behaviour is only worth adding when many users rely on that behaviour; one that only speeds up the build of a single project, such as Mathlib itself and not its users, doesn't qualify.

## Deliberate differences from stock Lean

Where leap differs from stock Lean on purpose, it is for soundness or for an honest measure of work. Any other observable difference is a bug.

- **Theorems are opaque to the kernel, and projections out of indexed families are refused.** Stock Lean 4.36 and 4.37 unfold theorems in the kernel and allow projections out of single-constructor inductive types with indices. Upstream Lean has merged both changes for 4.38 ([lean4#14896](https://github.com/leanprover/lean4/pull/14896), [lean4#16595](https://github.com/leanprover/lean4/pull/16595)), and leap follows them.
- **Published definitions are always kernel checked.** Stock Lean can skip the kernel check of a definition through `debug.skipKernelTC` or `addDeclWithoutChecking`. leap still checks every safe, total definition it publishes, so nothing unchecked enters an environment.
- **Kernel heartbeats count only work done.** leap's kernel charges heartbeats for the checking work it performs and adds no timeouts to match stock's counts. A check that times out in stock Lean can complete within the same budget in leap.
- **A refused inductive declaration leaves nothing behind.** When a metaprogram catches the error of a refused inductive declaration, stock Lean can leave its namespace and a placeholder axiom in the environment; leap leaves neither.

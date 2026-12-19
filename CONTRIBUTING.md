# Pull request checks

Open a pull request against `main`. When the PR's branch is in this repository, every push starts two parallel checks of the new head within a minute, once per commit; a newer push cancels the checks of the older head. A draft PR runs no checks; marking it ready for review starts them at its head. A PR from a fork runs once a maintainer approves its head commit in a review, and each new push waits for a new approval. The checks run the PR's own CI plan and scripts (`bench/ci/pr.json`, `bench/ci/job.sh`) on its merge with `main`, each job on a fresh VM without credentials, so a change to the CI is checked by the PR that makes it. GitHub shows the results on the tested commit. Passing both checks leaves the PR open.

- **Leap / Internal CI** runs the landing guards and compilation check, then the [CI gate's shards](bench/gate). They check Lean core, Lean tests, Rust tests and selected CompPoly, CompStark and Aeneas modules with their imports. A failed check identifies the failing stage or tests.
- **Leap / CLI smoke and performance** tests native calls and invalidation, then measures `leap build` on a [small project](bench/leap-build/root) after an edit and again with no changes. Four pairs alternate the base and proposed merge on one VM, with separate caches. The check shows the changes in median elapsed time and peak anonymous and shared memory.

A performance regression fails the second check when both the medians and at least three pairs exceed both thresholds. Wall time must grow by more than 10% and 50 ms. Memory must grow by more than 3% and 16 MiB. Ask the maintainer for the raw measurements or additional failure diagnostics.

The maintainers' own branches land through the project's landing tool, which checks each one merged with its line's current head and pushes exactly that merge. Their PRs carry the `land` label and the tool's verdict as their `Leap / Internal CI` check, run no other checks, and show as merged once they land.

[POLICIES.md](POLICIES.md) covers how leap is versioned and branched and what compatibility with Lean means for a change.

# Cached packages

`leap cache get` serves the packages listed in [`release/cached-packages.txt`](release/cached-packages.txt). To get a package cached, open a pull request that adds its line there. [release/README.md](release/README.md#binary-cache) explains what the line holds, what the builder does and when the cache appears.

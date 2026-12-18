# Releases

## Versions

A release tag is `<lean version>-<major>.<minor>`: the Lean version leap builds, then leap's own version, e.g. `4.36-0.9` for leap 0.9 building Lean 4.36. There are no patch releases: a fix ships as the next minor version, e.g. `4.36-0.10` after `4.36-0.9`.

One leap version can be released for several Lean versions, each a release of its own with its own binary and toolchain set, e.g. `4.35-0.9`, `4.36-0.9` and `4.37-0.9`. The same leap version means roughly the same leap across Lean versions: releases cut around the same time from similar leap code share a version, so a 4.35 release cut alongside `4.36-0.10` is `4.35-0.10`, whatever 4.35's previous release was. A Lean version can skip a leap version. [`tags.txt`](tags.txt) lists every published tag with its Lean version, and [`versions.txt`](versions.txt) each Lean version's newest tag and whether it is the active line.

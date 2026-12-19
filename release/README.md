# Releases

The release tooling. [POLICIES.md](../POLICIES.md) explains how releases are numbered and which Lean versions get them. [`tags.txt`](tags.txt) lists every published tag with its Lean version, and [`versions.txt`](versions.txt) each Lean version's newest tag and whether it is the active line.

## Publishing

A release is a build published under a tag. [`build.sh`](build.sh) builds a commit's release tarball, named by its commit, after the commit passes its validation. [`publish.sh`](publish.sh) publishes such a build as a tag: it names the tarball and its metadata by the tag, creates the GitHub Release at the build's commit with the tag's [CHANGELOG](../CHANGELOG.md) section as its notes, and adds the tag to `tags.txt` and `versions.txt`. The binary cache is built apart from the release, per package.

## Binary cache

`leap cache get` downloads a workspace's dependencies prebuilt from the release server, so that a first build compiles only the workspace's own modules. The cache holds the packages listed in [`cached-packages.txt`](cached-packages.txt), each at its tag of the release's Lean version (Mathlib's `v4.36.0` for Lean 4.36.0), built by the release's own binary. A dependency at another revision builds from source. An archive holds a workspace's dependencies whole, under the key of its largest package, which `leap cache get` looks up: a package that depends on a larger one (a library on Mathlib) has no archive of its own.

To get a package cached, open a pull request that adds a line to `cached-packages.txt`: the package's name as its lakefile gives it, its git URL, the module that imports what should be cached (usually the package's root) and a few words on what it is. The package needs a tag `vX.Y.Z` of each Lean version it is cached for, and must build with leap.

A builder runs daily and after each release. For each current release (the tags in `versions.txt`) and each listed package whose archive the server lacks, it does what a user does: it installs the release from GitHub into an empty home, makes a project that requires the package at its tag and imports its module, builds it, builds it again after a change to the project's module, packs the dependencies' builds (`leap cache pack`) and puts the archive on the server ([`cache-package.sh`](cache-package.sh), [`cache-publish.sh`](cache-publish.sh)). A package's cache appears within a day of its pull request merging or of a release. A package that does not build at a Lean version's tag gets no cache for that version. The server takes an archive only under the key it computes itself from the release's metadata and the package's tag and manifest ([`cache-key.py`](cache-key.py)), so a package's build publishes nothing but its own archive. What that archive holds comes from the package's build, which runs the package's code: listing a package trusts it as far as its own archive.

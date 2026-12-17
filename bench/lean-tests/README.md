# Lean's test suite through leap

The lane runs the test piles of Lean 4.35's test suite (`tests/CMakeLists.txt` of the pinned source, `~/code/leap-scratch/lean4-src`) that test what a build toolchain does, through stock Lean and through leap-elab (`run.py`; `board.py` writes the board, `daily.sh` runs it daily). Only the tests stock passes count.

## Piles run

| pile | source | what a test checks |
| --- | --- | --- |
| elab | `tests/elab` | the file's messages equal its `.out.expected`, exit status 0 |
| elab_fail | `tests/elab_fail` | likewise, exit status 1 |
| elab_bench | `tests/elab_bench` | as `elab` (the suite also benchmarks these files) |
| doc_examples | `doc/examples` | as `elab`, with the runner's options for the pile (`linter.all` off, no end positions) |
| compile | `tests/compile` | the file's `main` runs with the arguments, exit status and environment its `.init.sh` sets: its output (standard output and error, measurements normalized) equals the `.out.expected`, and its exit status is the expected |
| compile_bench | `tests/compile_bench` | as `compile` (the suite also benchmarks these files) |
| pkg | `tests/pkg` | each Lake package a test: its own `run_test.sh`, as Lean's suite runs a test directory (`with_env.sh`, `util.sh`'s checks), succeeds |
| docparse | `tests/docparse` | each case file `CASE.txt` a test: the pile's program `run_test.lean` (Lean's docstring parser on the case) runs with the case's name as its argument, its output equals `CASE.txt.out.expected` and it succeeds |

Each pile runs as its `run_test.sh` runs it: the runner's options, in the pile's directory, with `--root=..` for the elaboration piles in `tests/`. `doc/examples` runs without `--root`, so stock's module is the file's stem and ours `doc_examples.NAME`; their outputs show neither. Stock runs a `compile` file in each of the runner's modes the file does not opt out of (`.no_compile`, `.no_interpret`): compiled (`lean --c` with `compiler.postponeCompile` off, `leanc -O3 -DNDEBUG` against the shared runtime, then the binary) and interpreted (`lean --run` with `linter.all` off), and passes when every mode does. Our build elaborates and compiles the file as its module (`leap-elab build … MODULE --run-main ARG…`, with both options) and once it builds runs it in the module's environment as its executable runs, in a process of its own forked from the build: the module's own initializers (as the executable's `initialize` function for the module), then `main`, with the process's standard streams. That is our compiler's code, run by leap's runtime and native tier. (No file only `lean --run` runs has initializers of its own, which `lean --run` does not run.) A docparse case runs likewise: stock's `lean --run run_test.lean CASE`, our build of `run_test.lean` with `--run-main CASE`. A run pile's test runs, stock's and ours, in a copy of the pile's directory, so that what a program writes beside it stays out of the pinned source.

A package's `run_test.sh` runs with the stock toolchain first on its PATH for stock, and for ours with `leap` as `lake` before it (`leap-elab` run as `leap`, leap/src/cli.rs): `leap build` builds the targets and the workspace modules they import, as Lake's own code resolves them, from source over our own build of Lean core and the checkout's LeapMeta (the published complete set `deps/leap/NAME` that `bench/remote/leapmeta-key.py dir` names for the checkout's head, which the lane links as leap's base set for its toolchain), with no stock input, and prints their messages as Lake prints them; `leap exe` builds the executable and runs its file in the workspace's augmented environment (Lake's `augmentedEnvVars`, as `lake exe` runs it), a program executable that runs the root's `main` from the workspace's set on that toolchain set, `leap lean` builds the file's module, so that the script's own checks judge our builds and runs. A program that imports the package's modules at run time (Lean's `importModules`) finds no `.olean` files, which leap does not write. In a pile, a file with a setup script of its own (`.init.sh`, `.before.sh`, `.after.sh`), excluded from testing (`.no_test`), whose name is no module name or that imports modules outside Init, Std and Lean is skipped, with its reason on the board.

## Left out

These parts of the suite are not run, so the board's denominator does not count them.

| directory | reason |
| --- | --- |
| `doc/examples/compiler` | `leanmake` builds a binary, which then runs, which the lane does not run yet |
| `tests/pkg`: `mod_clash`, `ver_clash`, `rebuild`, `setup`, `path with spaces` | tests of Lake itself: dependency resolution, rebuild detection, `lean --setup`, paths |
| `tests/pkg`: `con-leche`, `con-ron`, `lean4lean`, `nanoda`, `leanchecker` | external kernel checkers and the leanchecker tool |
| `tests/pkg`: `user_plugin` | a native plugin loaded into `lean` |
| `tests/pkg`: `def_clash` | a workspace of several packages, which the lane builds one package at a time |
| `tests/pkg`: `signal`, `test_extern`, `user_ext` | excluded by Lean's suite itself, as flaky or nondeterministic |
| `tests/server`, `tests/server_interactive`, `tests/misc_dir/server_project` | Lean's language server (LSP requests), which a build toolchain does not have |
| `tests/lake` | Lake's own test suite, Lake's behaviour as a build system; it comes back when self-hosting runs a Lake that leap built, which the suite then tests |
| `tests/misc` | the `lean` executable's command line (`--help`, `--version`, its githash, unknown files and options) |
| `tests/misc_dir/plugin` | a native shared-library plugin loaded into the `lean` process |
| `tests/misc_dir/rc_sticky` | a C program against `lean.h`'s C runtime, which leap's runtime (lean-rt) does not replace |
| `tests/bench`, `tests/lake_bench`, `tests/misc_bench` | benchmarks of stock |
| `tests/lint.py` | lints the test suite's own files |
| `tests/elabissues`, `tests/ir`, `tests/lean`, `tests/playground`, `tests/simpperf` | not registered in `tests/CMakeLists.txt`, so not part of the suite |

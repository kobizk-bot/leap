# Seeded JavaScript differential fuzzing

The generator combines recursive expression trees with 66 randomized scenario grammars covering the frontend's syntax: mixed primitive/object coercions, arbitrary binary64 literals and signed zero, lone UTF-16 surrogates, descriptors and accessors, sparse arrays, lexical closures, labelled control flow, completion records, nested binding and assignment patterns, classes and `super`, symbols, user iterators, Map/Set, spread, optional chains, regular expressions and the supported built-ins. Each module exports `main`, returning intermediate values, side-effect traces and caught exception names.

Run from `typescript/semantics`, with Node 26 and the pinned Lean toolchain:

```sh
(cd ../parse && npm ci)
lake build jsrun
node --test test/fuzz/test.mjs
node test/fuzz/run.mjs 20261106 20000 12 /tmp/leap-fuzz-results
```

The four arguments are the unsigned 32-bit seed, program count, worker count and an output directory. A program depends only on its seed and index; scheduling does not change its source. `generate(seed, index)` in `generate.mjs` reproduces it. A new output directory starts a campaign. Reusing its directory resumes missing program indices and reductions, after checking the seed, requested count, Node and Lean versions, generator, reducer, frontend and semantics. Evaluator versions are recorded in the metadata. Twelve workers are suitable for a machine with at least twelve available CPUs.

Each worker imports the actual `ts2ast.ts` frontend. Its persistent Lean process uses `Batch.lean`, which calls the same `JS.Program.ofJson`, `JS.runExport` and `Outcome.serialize` definitions as `jsrun`, with 100000 fuel. Every evaluation starts from the semantics' fresh realm. Node evaluates each source as an ECMAScript module in a fresh VM context and runs the existing `serialize.mjs` inside that same context, so error classification uses the correct realm's intrinsics. The tests compare this pipeline with the existing `jsrun` and `node-run.mjs` subprocesses across every scenario family. Evaluations have the existing differential runner's sixty-second wall limit. Evaluator timeouts and process failures abort a campaign; they cannot silently count as a language mismatch or fuel exhaustion.

Classification is `pass`, `mismatch`, `unsupported` with its exact reason, `out-of-fuel`, or `frontend-rejected` with the frontend diagnostic. Node also evaluates modules for which Lean reports unsupported or fuel exhaustion. `programs.jsonl` records every seed/index, family and outcome; `summary.json` contains global and per-family counts and reason frequencies; `metadata.json` pins the source commit, harness hashes, toolchain, seed, fuel and worker count. Mismatches retain their original source and outcomes.

Every mismatch is automatically reduced. The reducer tries statement-list chunks, individual statements, redundant blocks and handlers, array elements, subexpressions and shorter expressions, repeatedly accepting only candidates that still produce two different supported outcomes. It stops at a fixed point under those reductions and rechecks the exact printed witness. Loop controls, while/do bodies, recursive function bodies and iterator `next` methods are protected to preserve termination. This is a local reduction minimum, not a claim of the globally shortest program. Evaluation results are memoized per worker. Each mismatch has a `.min.js` witness and a `.min.json` record with both outcomes and reduction statistics; its content hash supports deduplication.

Termination follows from construction: loops run at most three iterations per level, recursive calls decrease an integer initially at most four, custom iterators advance bounded counters, and collection callbacks add at most one fresh entry. Expression depth, array lengths and string repetition are bounded. Dynamic source execution, asynchronous code, generators and other frontend-rejected syntax are outside the grammar. Implementation-approximated Math, exponentiation, Date, locale operations and error messages are excluded. `parseInt` uses only radices 0, 2, 8, 10, 16 and 32, and its decimal inputs contain at most twenty significant digits, avoiding ECMA-262 §19.2.5 step 14's approximation allowances. Dynamic coercion can still reach explicitly unsupported operations such as function source-text conversion; these remain visible as unsupported results.

The checked-in campaign evidence and specification triage are in `results/`. The small distinct witnesses and their Node expectations live in `../programs/fuzz-found/`. Run their differential regression check with:

```sh
node test/fuzz/regressions.mjs
```

The regression command checks Node against the recorded Node outcome and Lean against the specification outcome. It exits nonzero for outstanding Lean defects. A separately identified Node deviation uses the specification result for Lean and the observed Node result for Node, so a correct Lean result does not become a false failing test.

Combine complete campaigns into a new evidence directory with `node test/fuzz/summarize.mjs OUTPUT_DIRECTORY RUN_DIRECTORY ...`. The summarizer checks campaign counts, source reproduction, metadata agreement and every saved reduction before writing deterministic compressed outcome and reduction logs, aggregate counts and the triage index. Its root classification recognizes the documented elision and sealed-function cases; an unfamiliar minimum stops aggregation for specification review.

Recheck all distinct archived minima with the original process-based runners using `node test/fuzz/verify-minima.mjs results/reductions.jsonl.gz NEW_VERIFICATION.json`. This checks the recorded Node and Lean outcomes independently of the persistent evaluators.

# Custom kernel for zk verification: zkPi baseline

This first experiment exercises an existing certificate checker in a real proving backend. It does not implement a new kernel. The input is zkPi's bundled Lean theorem:

```lean
theorem and_comm_custom (a b : Prop) : a ∧ b ↔ b ∧ a :=
  Iff.intro And.symm And.symm
```

The local zkPi checkout already contains a built Rust exporter/evaluator, CirC, its Mirage backend, and an SMT solver. Initially no SP1/RISC Zero compiler toolchain was installed. The certificate proof uses these existing local tools; a separately downloaded, pinned zklean guest and lightweight SP1 executor provide the VM execution experiment described below. Neither compiler-toolchain installation nor SP1 proving parameters are needed for that executor. There is no same-export, same-backend proving comparison yet.

## Reproduce

```sh
python3 protos/custom-kernel/run.py --zkpi-root /path/to/zkpi
```

`--phase valid` runs the honest proof; `--phase negative` runs mutations; the default runs both. Each phase also exercises native checking/simulation and regenerates the witness. The script requires the locally built binaries described in zkPi's `poc_prove.sh`, copies circuit sources into a temporary directory, renders dimensions from the export, and leaves the source checkout unchanged. On macOS it uses `/usr/bin/time -l` for CPU/resource observations; a restricted sandbox may need permission for the system counters.

Results are recorded incrementally in [results.json](results.json) with binary/source/input hashes, dimension counts, command exit codes, elapsed time, and available phase timings. Full compiler/prover logs are in `logs/`; the exported certificate log is gzip-compressed. SP1 stderr logs trim trailing whitespace. Numbers are single-run feasibility observations on a warm local machine, not repeated benchmark estimates. Time fields printed by CirC (`Compile Time`, `Setup`, `Prove`, `Verify`) are nanoseconds. Peak RSS from macOS is bytes. `RAYON_NUM_THREADS=4` bounds the backend's Rayon pool; this does not establish that every component uses exactly four threads.

## First honest proof, 2026-11-03

On macOS arm64 (14 logical CPUs), the honest certificate generated and verified successfully:

| Quantity | Observed |
| --- | ---: |
| Certificate rules / terms / lift records | 242 / 288 / 228 |
| Serialized input including public data and private certificate | 261,313 bytes |
| R1CS constraints before / after optimization | 681,362 / 646,909 |
| Circuit compilation | 19.952 s |
| Fresh setup | 152.416 s |
| Proof generation, including backend witness precomputation | 24.459 s |
| Verification, including verifying-key preparation and public-input evaluation | 0.0162 s |
| Total proof command | 197.531 s |
| Peak RSS for proof command | 6,309,773,312 bytes |

Native evaluation/checking and native certificate simulation each took roughly 0.25–0.36 seconds including export loading in the initial runs. The detailed results retain the most recent native runs; they are not proof-generation timings. No setup reuse or warm proof throughput was measured. Proof success establishes acceptance of this example by this circuit/backend, not soundness for all Lean inputs.

## What is being checked

The exporter constructs a typing/reduction certificate for the theorem. The native `prove` command performs simplification, type inference and definitional equality in zkPi's own evaluator. Native `sim` generates a certificate and exercises its Rust simulation; this is not a measurement of checking a pre-existing witness alone. Both include reading the 16 MB bundled export and translating its reachable objects. Neither is stock Lean nor an independent zkVM baseline.

The circuit checks certificate rules, term/public-prefix bindings, the root type and empty context. Its result is a public boolean: the input specifies `return true`, so a proof of a rejected certificate returning false does not count as acceptance. Public data also includes the type index, public terms, inductive descriptions, rule lists and axiom slots; private data includes proof rules, terms, lifts and contexts. This is the upstream circuit's encoding, not a dean statement-key integration or a formally proved Lean encoding.

Negative cases keep the honest witness otherwise unchanged:

- Change public `expected_type` from the theorem's type index to zero.
- Change the selected private root rule to rule zero, which is not a typing rule.

Require a nonzero exit from an unsatisfied-constraint/proof-verification failure and no `Success!` output. A timeout, missing dependency or crash for another reason does not count as rejection evidence. These two mutation tests do not constitute a soundness audit.

Both negative attempts completed and were rejected by Mirage's `verify_proof` with `InvalidProof` (exit 101): the changed statement in 204.372 s and the invalid root rule in 226.143 s. These attempts repeated compilation, setup and proving; their costs are not verifier-only latency. The executor build ran concurrently with parts of the negative attempts, so compare their acceptance outcomes, not their timings, with the isolated honest run.

## Coverage and proof artifacts

The export was bundled with zkPi's Lean 4.8.0-rc1 examples. It is not an export from the Lean 4.35 skipped-checking fixtures. The exact export and checker binaries are fingerprinted in results. The checkout has an edited `meta.zok`; this experiment ignores that file and renders its own from the template. Circuit sources and binaries are pinned by hash, not asserted to have been reproducibly rebuilt from the recorded Git commit.

Mirage's upstream `oneshot` generates parameters, creates a proof and invokes verification in process. It does not write the proof or verifying key to disk, so this run cannot report serialized proof size or provide a durable proof artifact. Fresh local setup is experimental, not a production ceremony. Public-input identity binding, checker/encoding soundness, and the proof system remain separate obligations.

## SP1 execution reproduction

The optional baseline uses [zklean at `42fe591`](https://github.com/ZeframLou/zklean/tree/42fe591). In a separate temporary checkout, download the `zklean-guest` asset from release `v0.1.0`; its SHA-256 must match `src/guest.json` (`82b0d2fa81ae953b394123804339a019b93be7f10c1adf76827e3fc063c3c3ef`). Build the native CLI with:

```sh
CARGO_BUILD_JOBS=2 cargo build --release --locked --features execute -p zklean-native
```

This requires `protoc` (our temporary installation was the official macOS ARM binary for 36.2; set `PROTOC` to its path). The Rust compiler was 1.97.1. Build time is setup work and excluded from execution observations.

From leap, run:

```sh
python3 protos/custom-kernel/export_sp1.py
python3 protos/custom-kernel/run_sp1.py --zklean-root /path/to/zklean
```

The exporter script uses installed Lean 4.35.0 to compile [AndComm.lean](AndComm.lean) and produce [and-comm-4.35.ndjson](and-comm-4.35.ndjson). The 229-line, 12,526-byte fixture has also been accepted by stock `leanchecker --from-export`. The SP1 runner checks the release ELF hash, invokes the actual guest executor, requires its committed statement to match native checking, and requires both to reject a theorem with its proof replaced by expression zero. It writes `sp1-results.json` and logs. This is execution only: the SP1 side produces no cryptographic proof.

The SP1 and zkPi runs prove/check the same source proposition, but use different Lean releases, export encodings, preprocessing and statement representations. Do not treat their raw cycle/constraint counts as a speedup ratio. Matching the full input semantics and public claim is still required for the intended comparison.

### SP1 observations, 2026-11-03

The real SP1 6.10.0 guest executed the valid fixture in 5,081,408 SDK-reported instructions (`total_instruction_count`, exposed as `cycles` by zklean). The command took 0.330 s and 112,263,168 bytes peak RSS; the native check took 0.201 s in its first invocation. These are single-run observations with startup/cache effects, not a native-versus-VM latency benchmark. The native and guest statement digests agreed, with no axioms reported. Full results are in [sp1-results.json](sp1-results.json).

Replacing the claim's proof with expression zero was rejected by both native checking and the actual guest (nonzero guest exit). Execution acceptance and the resulting instruction count are diagnostic results, not a zk proof or proof-generation time. The guest's published hash matched the pinned profile. No SP1 proving parameters were downloaded.

## Next comparison

Use these as reproducible certificate-circuit and VM-execution baselines. Match export semantics, supported features, preprocessing and public claims, then generate an actual SP1 proof for the matched example and compare proving costs. Profile certificate-circuit indexing and memory checks before designing a new checker: a small certificate need not imply a small R1CS. Add larger supported examples, computation-heavy inputs, and the shared malformed-environment corpus before making coverage or speed claims.

The [controlled coverage follow-up](coverage/README.md) tests quotients, eta conversion and indexed recursion, including a case where native checking succeeds but certificate simulation fails.

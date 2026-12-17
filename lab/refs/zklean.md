# zklean

## What it is

[ZeframLou/zklean](https://github.com/ZeframLou/zklean): "Formal verification for interconnected software". Turns a Lean proof about your code into a certificate containing a succinct zero-knowledge proof that some valid proof exists for your Lean specs, without revealing the proofs. Verification runs in TypeScript on Bun.

Pipeline: `lean4export` writes the module and everything it depends on; a preparation step replaces standard-library theorems with their statements and drops everything the claims do not reach; an [SP1](https://github.com/succinctlabs/sp1) 6.10.0 guest checks the export with a vendored, unmodified [nanoda](https://github.com/ammkrn/nanoda_lib) and commits a 32-byte digest of the claims and axioms; SP1 proves the execution as a STARK and wraps it in a Groth16 proof over BN254. The verifier is SP1's verifier compiled to WebAssembly, with the guest's verifying key pinned in the SDK.

## Claims

From the README:

- Certificates of about 1 KB regardless of proof length, with a 356-byte zk proof, checked in under a second without Lean or network access.
- Each claim is fingerprinted with its exact statement and definitions, so renaming cannot hide a change.
- A certificate lists every axiom its proofs rely on; the verifier chooses which to accept.
- Producing certificates needs Lean, Rust, a 6 GB prover download and about 20 GB of memory; proving the example takes 5 to 20 minutes.

## Verified

Checked at zklean `42fe591` by reading the code and running the verifier and the native checker (without the SP1 prover).

- **What the proof attests is a full kernel check of the hidden proofs**, by nanoda rather than Lean's kernel. The guest (`crates/guest/src/main.rs`, `crates/core/src/lib.rs`) parses the whole export, runs nanoda's `check_all_declars` (which panics on any ill-typed declaration, so no proof can be produced), requires each claim to be a theorem of a proposition, rejects exports that redefine any of the 31 constants nanoda evaluates natively (`Nat.add`, `Nat.gcd`, `String.ofList`, `Quot`, …) against their pinned Lean 4.35.0 identities, collects the axioms the claims use, and commits `SHA256("zklean/statement/1\0" ‖ canonicalJSON({format, claims, axioms}))`. Every axiom is permitted inside the guest and reported; the policy is applied by the verifier.
- **What is trusted**: nanoda's soundness and zklean's identity code; SP1 6.10.0 and its Groth16 trusted setup; the pinned verifying key matching the published guest; and a pinned Merkle table of Lean 4.35.0's 41,920 `Init` theorems, whose proofs are never checked in the guest (a library theorem the export uses is admitted as an axiom by a membership proof, and the axioms of its proof are reported in its place). Lean's kernel is trusted only for having checked `Init`.
- **The certificate verifies as claimed**: `bun src/cli.ts verify` on the bundled `percent.certificate.json` returns `verified` in 0.41 s wall clock and 54 MB, and fails (`invalid-certificate`) when a claim identity is altered. Running the same checked computation natively (`zklean-native check`, no SP1) on the bundled 15,938-line export takes 0.04 s and reproduces the digest `46dfb966…` that the Groth16 proof attests; pointing the claim's proof at another theorem's proof term makes the check panic. The 5-to-20-minute proving time is therefore roughly four orders of magnitude over the computation being proved.
- **The proof is zero-knowledge, but the default workflow publishes the proofs.** SP1's STARKs are not zero-knowledge; its Groth16 wrapper is, according to SP1's [security model](https://docs.succinct.xyz/docs/sp1/security/security-model), and proving runs locally on the CPU client. But `zklean prove` writes `CERT.ndjson`, the prepared export it proved (the claims' proof terms included), and the docs tell the author to publish it at the certificate's `source` URL. The bundled certificate's source, `percent.ndjson`, contains `percent_le_100` with its full proof term, plus 135 standard-library theorems with theirs. Since a proposition's identity omits its proof, a statements-only source would serve the same purpose; the tool does not produce one. As shipped, zklean delivers succinctness, not hiding.
- **Fingerprints** ("identities", `docs/ENCODING.md`, `crates/core/src/identity.rs`) are a SHA-256 Merkle DAG over canonical JSON of each term node, with references to other constants by their identity. Binder names, binder info and `let` nondependency flags are dropped; universe parameter names and the declaration's own name are kept. Any declaration whose type is a proposition is hashed as `{prop: {name, levelParams, type}}` with its value omitted, so an axiom and a theorem of the same proposition share an identity. Inductives are hashed as whole mutual blocks; recursors are derived, not hashed. No toolchain is folded in.

### Comparison with dean

zklean's identity is close to dean's **statement key**, not to dean's address. Both are proof-irrelevant and fold every dependency by content, a theorem appearing in a statement contributing its own statement-level hash, so a theorem's key is unchanged by any edit to a proof anywhere below it. dean's **address** keeps the value of theorems too, because it caches a kernel verdict on one specific proof. The two schemes cannot coincide byte for byte as they stand: dean folds binder names, `mdata` and universe parameter names (finer than the kernel's equivalence, on purpose) and the toolchain, hashes its own serialization of Lean `Expr`s, and treats only theorems as proof-irrelevant; zklean drops binder names, hashes canonical JSON of the export format, and treats any proposition-typed declaration as proof-irrelevant.

## Relevance

Goal 2 directly: the first working instance of "kernel check of a hidden Lean proof inside a zkVM", with a real certificate that verifies. It sets the baseline to beat on prover cost (minutes and 20 GB for an export nanoda checks in 40 ms) and shows the gaps a zk Lean stack must close: an export format that publishes statements without proofs, a library trusted by table rather than checked, and one hash scheme shared with the [content-addressed store](../ideas/content-addressed-store.md).

# Prototypes

One directory per prototype, named `<short-name>/`, with a README that states the question it answers, how to run it, and the result: a measurement against [`bench/`](../../bench), or why it is a dead end. A dead end stays, so nobody tries it twice.

- [Skipping local kernel checking](skip-local-type-checking/README.md): measured synthetic CLI latency and acceptance boundaries on Lean 4.35.0.

- [Custom kernel for zk verification](custom-kernel/README.md): actual zkPi circuit proof, rejection tests and a real SP1 guest execution baseline.

- [Full Mathlib kernel baseline](mathlib-kernel/README.md): audited complete safe environment, native replay, invalid-input gate and real Mathlib guest probes.

- [TypeScript as a Lean frontend](typescript-frontend/README.md): Lean files import a TypeScript insertion sort and a loop-based merge sort and prove each returns a sorted rearrangement when no element is NaN.

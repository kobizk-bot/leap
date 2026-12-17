# Certificate size

How large a certificate of a Lean check would be compared with the work of running a kernel, the quantity that decides whether a zk guest should check certificates rather than run a checker ([zk-kernel](../ideas/zk-kernel.md)).

## Method

Gregor's rust-opus checker (langbench's `rust-opus` at `1cd3e29`), an NbE kernel, with counters added by [certificate-size.patch](certificate-size.patch). Every judgment the checker establishes counts as one certificate node: a compound term evaluated (memo miss), a head reduction computed (delta, iota, quotient, let), a conversion step, an inference call. Memo and verdict-cache hits count separately, as references to existing nodes in a DAG certificate. Judgments made inside a conversion that returns false, including exhausted argument probes, are moved to "wasted": that is the search a certificate would not contain. Instructions are user-mode instructions (`perf stat -e instructions:u`) of the same revision without counters, plain release build (no PGO), `KERNEL_THREADS=4`, on the Arena's exports (`init.ndjson`, `mathlib.ndjson`; `~/code/leap-scratch/kernel-data/arena/_build/tests`).

## Result

| corpus | judgments kept | wasted | cache hits | instructions | per kept judgment | per node or reference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| init | 36.7 M | 0.15% | 19.4 M | 40.9 G | 1,110 | 730 |
| Std | 66.8 M | 0.27% | 35.4 M | 74.0 G | 1,110 | 720 |
| Mathlib | 771.5 M | 2.0% | 495.5 M | 1,042 G | 1,350 | 820 |

On Std, 17% of instructions are ingest (the `commit` thread: parsing, interning, dependency checks) and 83% checking. The hottest checking functions are hash-consing of spines and environments and memo bookkeeping: `neutral_app` 12%, `prune` (environment pruning for memo keys) 10%, `eval_memo` 10%, `extend` 9%, against `conv` at 4%.

The counts are a proxy. A Lean-native certificate would have its own rules, so node counts carry a constant factor either way, and work done in a failed conversion that later succeeds through a memo hit counts as wasted, so the wasted share is an upper bound.

## Reading

Failed search is not where a fast kernel spends its time: at most 2% of rust-opus's judgments on Mathlib lie inside failed conversions, so a certificate gains almost nothing by omitting search. What a certificate can remove is the per-judgment overhead, about 1,100 to 1,350 native instructions per kept judgment, most of it hashing, table lookups and environment pruning. A certificate checker would read the hash-consed indices and memo results from the witness and check them with memory checking or lookup arguments, which zk proof systems make cheap and a native checker cannot use. The gain over running a checker in a zkVM is therefore the ratio of about 1,100 instructions to the certificate checker's cost per node, plausibly 5 to 20x rather than orders of magnitude, and a Mathlib certificate has on the order of 1.3 G nodes and references.

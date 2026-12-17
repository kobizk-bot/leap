# String conformance tests

Run from `typescript/semantics` with Lean 4.35.0 and Node 26 on PATH:

```sh
lake build
node test/string/generate.mjs > /tmp/leap-string-vectors.jsonl
lake env lean --run test/string/Main.lean /tmp/leap-string-vectors.jsonl
rm /tmp/leap-string-vectors.jsonl
```

The deterministic generator uses Node's string operations as the oracle and emits JSON lines. UTF-16 code-unit arrays preserve lone surrogates across JSON parsing. The suite checks encoding, display decoding, code points and CodePointAt records, code-unit access, lexicographic comparison, substring bounds, concatenation, forward and backward search, includes/startsWith/endsWith, trimming, decimal formatting, and array-index keys. It tests every BMP code unit against Node's whitespace classification, including all 25 WhiteSpace and LineTerminator characters.

StringIndexOf returns not-found when fromIndex exceeds the length, unlike the position clamping performed by String.prototype.indexOf. The generator accounts for that distinction. StringLastIndexOf matches the specification on its domain (fromIndex + search length ≤ source length); the Lean operation also accepts larger natural-number bounds, searching the positions at or below the clamped bound. Prototype helpers accept natural-number positions after numeric conversion; endsWith takes an explicit end position.

The suite contains 33,966 vectors and 140,664 assertions. Proofs of UTF-16 round-trip, encoding concatenation, append length, strict total ordering, canonical array indices, and substring lengths are checked by `lake build` in `JS/String/Lemmas.lean`.

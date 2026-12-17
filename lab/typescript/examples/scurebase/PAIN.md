# scure-base verification boundary

The surveyed source is [paulmillr/scure-base at `aa43a49a52dee13a9f431096cfba9b4f3b345dbc`](https://github.com/paulmillr/scure-base/blob/aa43a49a52dee13a9f431096cfba9b4f3b345dbc/index.ts). No codec round-trip or decoding-validity theorem is claimed here.

| Candidate | Required source features |
| --- | --- |
| `base58.decode(base58.encode(bytes))` | The exported codec is assembled by higher-order `chain`, radix conversion, alphabet and join factories. Its implementation requires function-valued record fields, closures, typed byte arrays, nested array conversion and general integer radix arithmetic. The shallow generator accepts named first-order functions and primitive arrays, so a model of an isolated arithmetic helper would not establish this exported round trip. |
| `bech32.decode` validity or a decode/encode round trip | The factories capture encoding parameters and return method-bearing objects; decoding uses string splitting and case normalization, checksum helpers, general bitwise arithmetic, byte conversion and exceptions. These need semantic links and a contract for the composed codec, including length, alphabet, padding and checksum checks. |

Unsigned midpoint shift support covers `>>> 1` on bounded nonnegative integers. It does not establish the general bit operations, radix conversion or checksum algebra required by these codecs.

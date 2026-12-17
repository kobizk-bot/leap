# test262 results

Suite: tc39/test262 at `d11543772591a5c24b3229e6195a74c73e56032e`. Semantics: `9e82097f24dfa3bac4993bfdf40424e75a018863`, leanprover/lean4:v4.35.0. Node v26.12.1; Lean fuel 10000; 12 workers; 20s wall time per test; 4 GiB address-space limit per worker and inherited by its children; 256 MiB Node old space.

Each selected positive/runtime-negative test is the official harness and body concatenated as one strict ECMAScript module. These counts describe the subset under module execution; they are not an official test262 conformance score. Frontend rejections and unsupported aborts are separate from JavaScript failures. Node checks every candidate failure using the identical module; an incompatible Node outcome is reported separately.

Early negatives: correctly-rejected: 2837; unsupported-or-module-only: 13. Only syntax rejections confirmed by Node count as correctly rejected.

| Directory (recursive) | pass | fail | unsupported | limit | frontend-rejected | out-of-fuel | resource-limit | module-incompatible | early-negative | skipped |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| TOTAL | 14537 | 18 | 2623 | 0 | 3774 | 3 | 448 | 75 | 2850 | 13120 |
| test | 14537 | 18 | 2623 | 0 | 3774 | 3 | 448 | 75 | 2850 | 13120 |
| test/built-ins | 7510 | 17 | 1203 | 0 | 2392 | 3 | 448 | 46 | 192 | 1805 |
| test/built-ins/AggregateError | 11 | 0 | 1 | 0 | 10 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/AggregateError/prototype | 2 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Array | 2217 | 0 | 257 | 0 | 296 | 0 | 0 | 6 | 0 | 307 |
| test/built-ins/Array/from | 25 | 0 | 10 | 0 | 6 | 0 | 0 | 2 | 0 | 4 |
| test/built-ins/Array/fromAsync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 95 |
| test/built-ins/Array/isArray | 21 | 0 | 3 | 0 | 2 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/length | 22 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/of | 1 | 0 | 8 | 0 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype | 2107 | 0 | 229 | 0 | 278 | 0 | 0 | 4 | 0 | 194 |
| test/built-ins/Array/prototype/at | 7 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/concat | 36 | 0 | 9 | 0 | 13 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Array/prototype/copyWithin | 0 | 0 | 32 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/entries | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/every | 181 | 0 | 14 | 0 | 14 | 0 | 0 | 1 | 0 | 8 |
| test/built-ins/Array/prototype/fill | 15 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype/filter | 191 | 0 | 19 | 0 | 17 | 0 | 0 | 1 | 0 | 14 |
| test/built-ins/Array/prototype/find | 13 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/findIndex | 13 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/findLast | 14 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/findLastIndex | 14 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/flat | 9 | 0 | 5 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/flatMap | 10 | 0 | 5 | 0 | 6 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype/forEach | 158 | 0 | 10 | 0 | 13 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/includes | 21 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Array/prototype/indexOf | 173 | 0 | 9 | 0 | 12 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Array/prototype/join | 14 | 0 | 3 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/keys | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/lastIndexOf | 170 | 0 | 9 | 0 | 13 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/map | 170 | 0 | 15 | 0 | 17 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/Array/prototype/pop | 12 | 0 | 5 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/push | 14 | 0 | 5 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/reduce | 218 | 0 | 10 | 0 | 24 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/reduceRight | 220 | 0 | 10 | 0 | 22 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/reverse | 7 | 0 | 4 | 0 | 5 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/shift | 11 | 0 | 3 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/slice | 48 | 0 | 9 | 0 | 4 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/Array/prototype/some | 181 | 0 | 15 | 0 | 13 | 0 | 0 | 1 | 0 | 9 |
| test/built-ins/Array/prototype/sort | 39 | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Array/prototype/splice | 54 | 0 | 13 | 0 | 6 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/Symbol.unscopables | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Array/prototype/toLocaleString | 0 | 0 | 5 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/toReversed | 11 | 0 | 1 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toSorted | 14 | 0 | 1 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toSpliced | 23 | 0 | 2 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toString | 5 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/unshift | 11 | 0 | 5 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/values | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/with | 13 | 0 | 3 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/Symbol.species | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/ArrayIteratorPrototype | 5 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/ArrayIteratorPrototype/next | 3 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/ArrayIteratorPrototype/Symbol.toStringTag | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/AsyncFunction | 7 | 0 | 3 | 0 | 6 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Boolean | 23 | 0 | 13 | 0 | 11 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Boolean/prototype | 8 | 0 | 8 | 0 | 8 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Boolean/prototype/constructor | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Boolean/prototype/toString | 3 | 0 | 4 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Boolean/prototype/valueOf | 3 | 0 | 4 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Error | 28 | 0 | 8 | 0 | 14 | 0 | 0 | 1 | 0 | 42 |
| test/built-ins/Error/isError | 0 | 0 | 7 | 0 | 1 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Error/prototype | 19 | 0 | 0 | 0 | 9 | 0 | 0 | 1 | 0 | 36 |
| test/built-ins/Error/prototype/constructor | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/message | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/name | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/stack | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 35 |
| test/built-ins/Error/prototype/toString | 12 | 0 | 0 | 0 | 3 | 0 | 0 | 1 | 0 | 1 |
| test/built-ins/Function | 72 | 0 | 253 | 0 | 44 | 0 | 0 | 2 | 0 | 138 |
| test/built-ins/Function/internals | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Function/internals/Call | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Function/internals/Construct | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Function/length | 1 | 0 | 3 | 0 | 9 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype | 62 | 0 | 167 | 0 | 31 | 0 | 0 | 0 | 0 | 49 |
| test/built-ins/Function/prototype/apply | 12 | 0 | 24 | 0 | 3 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Function/prototype/arguments | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/bind | 15 | 0 | 70 | 0 | 7 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Function/prototype/call | 13 | 0 | 25 | 0 | 5 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Function/prototype/caller | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/caller-arguments | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/constructor | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/Symbol.hasInstance | 6 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Function/prototype/toString | 6 | 0 | 45 | 0 | 4 | 0 | 0 | 0 | 0 | 25 |
| test/built-ins/GeneratorFunction | 3 | 0 | 8 | 0 | 9 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/GeneratorFunction/prototype | 2 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/GeneratorPrototype | 47 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/GeneratorPrototype/next | 10 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/GeneratorPrototype/return | 19 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/GeneratorPrototype/throw | 18 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/isFinite | 12 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/isNaN | 12 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Iterator | 1 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 679 |
| test/built-ins/Iterator/concat | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 40 |
| test/built-ins/Iterator/from | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Iterator/prototype | 1 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 530 |
| test/built-ins/Iterator/prototype/chunks | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 40 |
| test/built-ins/Iterator/prototype/constructor | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Iterator/prototype/drop | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 36 |
| test/built-ins/Iterator/prototype/every | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 34 |
| test/built-ins/Iterator/prototype/filter | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 39 |
| test/built-ins/Iterator/prototype/find | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 33 |
| test/built-ins/Iterator/prototype/flatMap | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 47 |
| test/built-ins/Iterator/prototype/forEach | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/built-ins/Iterator/prototype/includes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 |
| test/built-ins/Iterator/prototype/join | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/Iterator/prototype/map | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 38 |
| test/built-ins/Iterator/prototype/reduce | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 32 |
| test/built-ins/Iterator/prototype/some | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 34 |
| test/built-ins/Iterator/prototype/Symbol.dispose | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Iterator/prototype/Symbol.iterator | 1 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Iterator/prototype/Symbol.toStringTag | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Iterator/prototype/take | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 35 |
| test/built-ins/Iterator/prototype/toArray | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Iterator/prototype/windows | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 42 |
| test/built-ins/Iterator/zip | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 38 |
| test/built-ins/Iterator/zipKeyed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 |
| test/built-ins/JSON | 80 | 0 | 9 | 0 | 25 | 0 | 0 | 0 | 0 | 52 |
| test/built-ins/JSON/isRawJSON | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/JSON/parse | 44 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 17 |
| test/built-ins/JSON/rawJSON | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/JSON/stringify | 33 | 0 | 9 | 0 | 6 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Map | 105 | 0 | 0 | 0 | 41 | 0 | 0 | 0 | 0 | 58 |
| test/built-ins/Map/groupBy | 12 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Map/prototype | 68 | 0 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 54 |
| test/built-ins/Map/prototype/clear | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/delete | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/entries | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/forEach | 13 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Map/prototype/get | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/getOrInsert | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/Map/prototype/getOrInsertComputed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Map/prototype/has | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/keys | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/set | 9 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/size | 7 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Map/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Map/prototype/values | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/Symbol.species | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/MapIteratorPrototype | 8 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/MapIteratorPrototype/next | 8 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math | 146 | 0 | 21 | 0 | 119 | 0 | 0 | 0 | 0 | 41 |
| test/built-ins/Math/abs | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/acos | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/acosh | 3 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/asin | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/asinh | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/atan | 3 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/atan2 | 7 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/atanh | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/cbrt | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/ceil | 7 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/clz32 | 0 | 0 | 6 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/cos | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/cosh | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/E | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/exp | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/expm1 | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/f16round | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Math/floor | 7 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/fround | 0 | 0 | 5 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/hypot | 7 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/imul | 0 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/LN10 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/LN2 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/log | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/log10 | 0 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/LOG10E | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/log1p | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/log2 | 0 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/LOG2E | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/max | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/min | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/PI | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/pow | 23 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/random | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/round | 7 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sign | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sin | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sinh | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sqrt | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/SQRT1_2 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/SQRT2 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/sumPrecise | 0 | 0 | 5 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/tan | 5 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/tanh | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/trunc | 8 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/NativeErrors | 24 | 0 | 14 | 0 | 44 | 0 | 0 | 0 | 0 | 12 |
| test/built-ins/NativeErrors/EvalError | 0 | 0 | 6 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/EvalError/prototype | 0 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/RangeError | 6 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/RangeError/prototype | 2 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/ReferenceError | 6 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/ReferenceError/prototype | 2 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/SyntaxError | 6 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/SyntaxError/prototype | 2 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/TypeError | 6 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/TypeError/prototype | 2 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/URIError | 0 | 0 | 6 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/URIError/prototype | 0 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number | 178 | 0 | 94 | 0 | 52 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Number/isFinite | 3 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/isInteger | 4 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/isNaN | 2 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/isSafeInteger | 5 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/MAX_VALUE | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/MIN_VALUE | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/NEGATIVE_INFINITY | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/parseFloat | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/parseInt | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/POSITIVE_INFINITY | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/prototype | 62 | 0 | 77 | 0 | 22 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Number/prototype/toExponential | 0 | 0 | 11 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toFixed | 8 | 0 | 3 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Number/prototype/toLocaleString | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toPrecision | 0 | 0 | 13 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toString | 43 | 0 | 43 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/valueOf | 3 | 0 | 4 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object | 1670 | 0 | 285 | 0 | 1240 | 0 | 0 | 33 | 0 | 183 |
| test/built-ins/Object/assign | 22 | 0 | 6 | 0 | 3 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Object/create | 161 | 0 | 26 | 0 | 125 | 0 | 0 | 6 | 0 | 2 |
| test/built-ins/Object/defineProperties | 248 | 0 | 21 | 0 | 356 | 0 | 0 | 3 | 0 | 4 |
| test/built-ins/Object/defineProperty | 493 | 0 | 44 | 0 | 575 | 0 | 0 | 6 | 0 | 13 |
| test/built-ins/Object/entries | 11 | 0 | 3 | 0 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/freeze | 18 | 0 | 5 | 0 | 24 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Object/fromEntries | 21 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/getOwnPropertyDescriptor | 222 | 0 | 62 | 0 | 14 | 0 | 0 | 11 | 0 | 1 |
| test/built-ins/Object/getOwnPropertyDescriptors | 7 | 0 | 2 | 0 | 3 | 0 | 0 | 1 | 0 | 5 |
| test/built-ins/Object/getOwnPropertyNames | 22 | 0 | 3 | 0 | 15 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/getOwnPropertySymbols | 4 | 0 | 1 | 0 | 2 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/getPrototypeOf | 28 | 0 | 8 | 0 | 1 | 0 | 0 | 1 | 0 | 1 |
| test/built-ins/Object/groupBy | 12 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/hasOwn | 58 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/internals | 2 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/internals/DefineOwnProperty | 2 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/is | 15 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/isExtensible | 32 | 0 | 2 | 0 | 1 | 0 | 0 | 2 | 0 | 1 |
| test/built-ins/Object/isFrozen | 51 | 0 | 4 | 0 | 1 | 0 | 0 | 1 | 0 | 2 |
| test/built-ins/Object/isSealed | 25 | 0 | 4 | 0 | 1 | 0 | 0 | 1 | 0 | 2 |
| test/built-ins/Object/keys | 30 | 0 | 3 | 0 | 20 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Object/preventExtensions | 13 | 0 | 1 | 0 | 23 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/prototype | 109 | 0 | 16 | 0 | 27 | 0 | 0 | 0 | 0 | 96 |
| test/built-ins/Object/prototype/__defineGetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Object/prototype/__defineSetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Object/prototype/__lookupGetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/__lookupSetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/__proto__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 15 |
| test/built-ins/Object/prototype/constructor | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/prototype/hasOwnProperty | 60 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/isPrototypeOf | 5 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/prototype/propertyIsEnumerable | 10 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/toLocaleString | 0 | 0 | 7 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/toString | 14 | 0 | 5 | 0 | 6 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/valueOf | 11 | 0 | 4 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/seal | 23 | 0 | 37 | 0 | 26 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Object/setPrototypeOf | 6 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/values | 9 | 0 | 4 | 0 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/parseFloat | 48 | 0 | 2 | 0 | 2 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/parseInt | 47 | 0 | 4 | 0 | 2 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise | 524 | 0 | 24 | 0 | 70 | 0 | 0 | 2 | 0 | 112 |
| test/built-ins/Promise/all | 85 | 0 | 3 | 0 | 9 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/allKeyed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 45 |
| test/built-ins/Promise/allSettled | 89 | 0 | 3 | 0 | 11 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/allSettledKeyed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 |
| test/built-ins/Promise/any | 77 | 0 | 9 | 0 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/prototype | 103 | 0 | 1 | 0 | 12 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Promise/prototype/catch | 10 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/prototype/finally | 21 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Promise/prototype/then | 68 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Promise/race | 84 | 0 | 4 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/reject | 10 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/resolve | 25 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/Symbol.species | 2 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Promise/try | 4 | 0 | 4 | 0 | 4 | 0 | 0 | 2 | 0 | 1 |
| test/built-ins/Promise/withResolvers | 4 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp | 1053 | 0 | 58 | 0 | 102 | 0 | 448 | 1 | 192 | 25 |
| test/built-ins/RegExp/CharacterClassEscapes | 6 | 0 | 0 | 0 | 0 | 0 | 6 | 0 | 0 | 0 |
| test/built-ins/RegExp/dotall | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/escape | 15 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/RegExp/lookBehind | 17 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/match-indices | 7 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/named-groups | 33 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/property-escapes | 2 | 0 | 7 | 0 | 0 | 0 | 441 | 0 | 163 | 0 |
| test/built-ins/RegExp/property-escapes/generated | 0 | 0 | 7 | 0 | 0 | 0 | 441 | 0 | 21 | 0 |
| test/built-ins/RegExp/property-escapes/generated/strings | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 | 21 | 0 |
| test/built-ins/RegExp/prototype | 342 | 0 | 12 | 0 | 82 | 0 | 0 | 1 | 29 | 21 |
| test/built-ins/RegExp/prototype/dotAll | 3 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/exec | 68 | 0 | 5 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/flags | 12 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/prototype/global | 3 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/hasIndices | 3 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/ignoreCase | 3 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/multiline | 3 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/source | 2 | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/sticky | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/Symbol.match | 49 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/Symbol.matchAll | 22 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/Symbol.replace | 62 | 0 | 2 | 0 | 4 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/RegExp/prototype/Symbol.search | 19 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/Symbol.split | 38 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/RegExp/prototype/test | 35 | 0 | 4 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/toString | 1 | 0 | 0 | 0 | 4 | 0 | 0 | 1 | 0 | 3 |
| test/built-ins/RegExp/prototype/unicode | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/RegExp/prototype/unicodeSets | 4 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 29 | 1 |
| test/built-ins/RegExp/regexp-modifiers | 70 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/regexp-modifiers/syntax | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/regexp-modifiers/syntax/valid | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/Symbol.species | 1 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/unicodeSets | 75 | 0 | 39 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExp/unicodeSets/generated | 75 | 0 | 39 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExpStringIteratorPrototype | 13 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/RegExpStringIteratorPrototype/next | 12 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set | 281 | 0 | 0 | 0 | 75 | 0 | 0 | 0 | 0 | 27 |
| test/built-ins/Set/prototype | 264 | 0 | 0 | 0 | 70 | 0 | 0 | 0 | 0 | 23 |
| test/built-ins/Set/prototype/add | 16 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/clear | 14 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/constructor | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/delete | 15 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/difference | 21 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/entries | 12 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/forEach | 27 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Set/prototype/has | 25 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/intersection | 21 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/isDisjointFrom | 18 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/isSubsetOf | 16 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/isSupersetOf | 18 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/keys | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/size | 3 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/Symbol.toStringTag | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/symmetricDifference | 21 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/union | 22 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/values | 13 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/Symbol.species | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/SetIteratorPrototype | 8 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/SetIteratorPrototype/next | 8 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String | 849 | 17 | 146 | 0 | 162 | 1 | 0 | 1 | 0 | 47 |
| test/built-ins/String/fromCharCode | 10 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/fromCodePoint | 7 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype | 755 | 17 | 120 | 0 | 140 | 1 | 0 | 0 | 0 | 40 |
| test/built-ins/String/prototype/at | 7 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String/prototype/charAt | 22 | 0 | 2 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/charCodeAt | 17 | 0 | 2 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/codePointAt | 12 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/concat | 14 | 0 | 3 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/constructor | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String/prototype/endsWith | 23 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/includes | 23 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/indexOf | 31 | 0 | 8 | 0 | 5 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/isWellFormed | 0 | 0 | 3 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/lastIndexOf | 16 | 0 | 4 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/localeCompare | 4 | 0 | 4 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/match | 39 | 3 | 2 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/matchAll | 17 | 2 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/normalize | 0 | 0 | 10 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/padEnd | 9 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/padStart | 9 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/repeat | 11 | 0 | 0 | 0 | 3 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/replace | 39 | 3 | 7 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/replaceAll | 37 | 3 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/search | 32 | 3 | 2 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/slice | 30 | 0 | 3 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/split | 91 | 3 | 18 | 0 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/startsWith | 17 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/substring | 36 | 0 | 5 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/Symbol.iterator | 2 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLocaleLowerCase | 6 | 0 | 16 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLocaleUpperCase | 6 | 0 | 14 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLowerCase | 18 | 0 | 6 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toString | 3 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype/toUpperCase | 16 | 0 | 4 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toWellFormed | 0 | 0 | 3 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trim | 124 | 0 | 3 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trimEnd | 19 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trimStart | 19 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/valueOf | 3 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/raw | 0 | 0 | 21 | 0 | 8 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/StringIteratorPrototype | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/StringIteratorPrototype/next | 3 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Symbol | 34 | 0 | 1 | 0 | 34 | 0 | 0 | 0 | 0 | 29 |
| test/built-ins/Symbol/asyncDispose | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Symbol/asyncIterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/dispose | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Symbol/for | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/hasInstance | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/isConcatSpreadable | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/iterator | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/keyFor | 3 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/match | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/matchAll | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/prototype | 18 | 0 | 1 | 0 | 13 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Symbol/prototype/description | 5 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Symbol/prototype/Symbol.toPrimitive | 5 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Symbol/prototype/toString | 3 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/prototype/valueOf | 4 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/replace | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/search | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/species | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/split | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/toPrimitive | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/toStringTag | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/unscopables | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language | 7027 | 1 | 1420 | 0 | 1382 | 0 | 0 | 29 | 2658 | 11315 |
| test/language/arguments-object | 94 | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 1 | 157 |
| test/language/arguments-object/mapped | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 43 |
| test/language/arguments-object/unmapped | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/asi | 66 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 35 | 0 |
| test/language/block-scope | 37 | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 83 | 19 |
| test/language/block-scope/leave | 14 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/return-from | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/shadowing | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/syntax | 6 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 83 | 19 |
| test/language/block-scope/syntax/for-in | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 5 | 0 |
| test/language/block-scope/syntax/function-declarations | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| test/language/block-scope/syntax/redeclaration | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 73 | 19 |
| test/language/block-scope/syntax/redeclaration-global | 1 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/comments | 12 | 0 | 0 | 0 | 7 | 0 | 0 | 2 | 8 | 23 |
| test/language/comments/hashbang | 0 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 2 | 23 |
| test/language/computed-property-names | 48 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/basics | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/accessor | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/method | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/static | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/accessor | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/method | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/property | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/to-name-side-effects | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/destructuring | 14 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/language/destructuring/binding | 14 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/language/destructuring/binding/syntax | 11 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/directive-prologue | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 62 |
| test/language/eval-code | 0 | 0 | 0 | 0 | 122 | 0 | 0 | 0 | 0 | 225 |
| test/language/eval-code/direct | 0 | 0 | 0 | 0 | 64 | 0 | 0 | 0 | 0 | 222 |
| test/language/eval-code/indirect | 0 | 0 | 0 | 0 | 58 | 0 | 0 | 0 | 0 | 3 |
| test/language/export | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| test/language/expressions | 3327 | 0 | 853 | 0 | 522 | 0 | 0 | 8 | 1044 | 5402 |
| test/language/expressions/addition | 25 | 0 | 15 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/array | 43 | 0 | 4 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/arrow-function | 182 | 0 | 29 | 0 | 11 | 0 | 0 | 0 | 91 | 30 |
| test/language/expressions/arrow-function/arrow | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/arrow-function/dstr | 140 | 0 | 26 | 0 | 8 | 0 | 0 | 0 | 57 | 0 |
| test/language/expressions/arrow-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/arrow-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/arrow-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/arrow-function/syntax | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 6 |
| test/language/expressions/arrow-function/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 0 |
| test/language/expressions/assignment | 245 | 0 | 31 | 0 | 40 | 0 | 0 | 0 | 87 | 82 |
| test/language/expressions/assignment/destructuring | 5 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/assignment/dstr | 167 | 0 | 28 | 0 | 28 | 0 | 0 | 0 | 77 | 68 |
| test/language/expressions/assignmenttargettype | 4 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 312 | 7 |
| test/language/expressions/async-arrow-function | 19 | 0 | 3 | 0 | 1 | 0 | 0 | 0 | 29 | 8 |
| test/language/expressions/async-arrow-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/async-arrow-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/async-arrow-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/async-function | 33 | 0 | 2 | 0 | 4 | 0 | 0 | 0 | 35 | 19 |
| test/language/expressions/async-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/language/expressions/async-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/async-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/async-generator | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 622 |
| test/language/expressions/async-generator/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 372 |
| test/language/expressions/async-generator/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/language/expressions/async-generator/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/async-generator/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/await | 4 | 0 | 7 | 0 | 6 | 0 | 0 | 0 | 3 | 2 |
| test/language/expressions/bitwise-and | 10 | 0 | 12 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/bitwise-not | 9 | 0 | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/bitwise-or | 10 | 0 | 12 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/bitwise-xor | 10 | 0 | 12 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/call | 56 | 0 | 8 | 0 | 15 | 0 | 0 | 0 | 1 | 12 |
| test/language/expressions/class | 890 | 0 | 148 | 0 | 209 | 0 | 0 | 0 | 210 | 2652 |
| test/language/expressions/class/accessor-name-inst | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/class/accessor-name-static | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/class/async-gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/expressions/class/async-gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-method | 9 | 0 | 4 | 0 | 2 | 0 | 0 | 0 | 12 | 5 |
| test/language/expressions/class/async-method-static | 13 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 12 | 5 |
| test/language/expressions/class/async-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/decorator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/class/decorator/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/class/decorator/syntax/class-valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/class/decorator/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/class/dstr | 560 | 0 | 104 | 0 | 32 | 0 | 0 | 0 | 48 | 1176 |
| test/language/expressions/class/elements | 56 | 0 | 1 | 0 | 166 | 0 | 0 | 0 | 85 | 1170 |
| test/language/expressions/class/elements/async-gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/expressions/class/elements/async-gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/expressions/class/elements/async-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/class/elements/async-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/class/elements/evaluation-error | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/class/elements/gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/expressions/class/elements/gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/expressions/class/elements/private-accessor-name | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/expressions/class/elements/private-methods | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/elements/syntax | 9 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 27 | 209 |
| test/language/expressions/class/elements/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 27 | 195 |
| test/language/expressions/class/elements/syntax/early-errors/delete | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 96 |
| test/language/expressions/class/elements/syntax/early-errors/invalid-names | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/expressions/class/elements/syntax/valid | 9 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 14 |
| test/language/expressions/class/gen-method | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/expressions/class/gen-method-static | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/expressions/class/gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/method | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/expressions/class/method-static | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/expressions/class/method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/subclass-builtins | 13 | 0 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 17 |
| test/language/expressions/coalesce | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 2 |
| test/language/expressions/comma | 2 | 0 | 2 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/compound-assignment | 176 | 0 | 122 | 0 | 9 | 0 | 0 | 0 | 34 | 114 |
| test/language/expressions/concatenation | 3 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/conditional | 9 | 0 | 8 | 0 | 1 | 0 | 0 | 0 | 2 | 2 |
| test/language/expressions/delete | 0 | 0 | 0 | 0 | 42 | 0 | 0 | 0 | 2 | 25 |
| test/language/expressions/division | 23 | 0 | 13 | 0 | 2 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/does-not-equals | 15 | 0 | 12 | 0 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/dynamic-import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1005 |
| test/language/expressions/dynamic-import/assignment-expression | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/expressions/dynamic-import/catch | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 176 |
| test/language/expressions/dynamic-import/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 23 |
| test/language/expressions/dynamic-import/import-defer | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/dynamic-import/import-defer/import-defer-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/dynamic-import/import-defer/import-defer-transitive-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/dynamic-import/import-defer/sync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/dynamic-import/import-defer/sync-dependency-of-deferred-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/dynamic-import/namespace | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 67 |
| test/language/expressions/dynamic-import/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 566 |
| test/language/expressions/dynamic-import/syntax/invalid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 374 |
| test/language/expressions/dynamic-import/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 192 |
| test/language/expressions/dynamic-import/usage | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 108 |
| test/language/expressions/equals | 25 | 0 | 11 | 0 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/exponentiation | 24 | 0 | 5 | 0 | 1 | 0 | 0 | 0 | 7 | 7 |
| test/language/expressions/function | 158 | 0 | 26 | 0 | 11 | 0 | 0 | 0 | 29 | 40 |
| test/language/expressions/function/dstr | 140 | 0 | 26 | 0 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/expressions/function/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/generators | 182 | 0 | 26 | 0 | 13 | 0 | 0 | 0 | 40 | 29 |
| test/language/expressions/generators/dstr | 140 | 0 | 26 | 0 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/expressions/generators/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/generators/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/generators/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/greater-than | 26 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/greater-than-or-equal | 22 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/grouping | 1 | 0 | 4 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/import.meta | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 22 |
| test/language/expressions/import.meta/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 18 |
| test/language/expressions/in | 10 | 0 | 3 | 0 | 1 | 0 | 0 | 0 | 1 | 21 |
| test/language/expressions/instanceof | 22 | 0 | 19 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/left-shift | 22 | 0 | 15 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/less-than | 22 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/less-than-or-equal | 26 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/logical-and | 10 | 0 | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/logical-assignment | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 81 |
| test/language/expressions/logical-not | 12 | 0 | 4 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/logical-or | 8 | 0 | 7 | 0 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/member-expression | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/modulus | 19 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/multiplication | 20 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/new | 44 | 0 | 7 | 0 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/new.target | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 12 |
| test/language/expressions/object | 558 | 0 | 71 | 0 | 50 | 0 | 0 | 0 | 96 | 395 |
| test/language/expressions/object/dstr | 280 | 0 | 52 | 0 | 16 | 0 | 0 | 0 | 24 | 189 |
| test/language/expressions/object/method-definition | 66 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 60 | 162 |
| test/language/expressions/object/method-definition/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/expressions/object/method-definition/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/object/method-definition/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/optional-chaining | 16 | 0 | 4 | 0 | 6 | 0 | 0 | 0 | 12 | 0 |
| test/language/expressions/postfix-decrement | 10 | 0 | 8 | 0 | 0 | 0 | 0 | 1 | 8 | 10 |
| test/language/expressions/postfix-increment | 10 | 0 | 8 | 0 | 0 | 0 | 0 | 1 | 9 | 10 |
| test/language/expressions/prefix-decrement | 10 | 0 | 8 | 0 | 0 | 0 | 0 | 1 | 5 | 10 |
| test/language/expressions/prefix-increment | 10 | 0 | 8 | 0 | 0 | 0 | 0 | 1 | 4 | 10 |
| test/language/expressions/property-accessors | 13 | 0 | 4 | 0 | 2 | 0 | 0 | 1 | 1 | 0 |
| test/language/expressions/relational | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/right-shift | 16 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/strict-does-not-equals | 12 | 0 | 7 | 0 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/strict-equals | 12 | 0 | 7 | 0 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/subtraction | 18 | 0 | 13 | 0 | 1 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/super | 71 | 0 | 10 | 0 | 9 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/tagged-template | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/template-literal | 26 | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 16 | 0 |
| test/language/expressions/this | 0 | 0 | 2 | 0 | 1 | 0 | 0 | 1 | 1 | 1 |
| test/language/expressions/typeof | 6 | 0 | 5 | 0 | 1 | 0 | 0 | 2 | 0 | 2 |
| test/language/expressions/unary-minus | 7 | 0 | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/unary-plus | 8 | 0 | 6 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/unsigned-right-shift | 22 | 0 | 15 | 0 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/void | 5 | 0 | 3 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/yield | 56 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 3 | 2 |
| test/language/function-code | 83 | 0 | 17 | 0 | 6 | 0 | 0 | 2 | 0 | 109 |
| test/language/future-reserved-words | 22 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 26 | 7 |
| test/language/global-code | 0 | 0 | 10 | 0 | 7 | 0 | 0 | 6 | 8 | 11 |
| test/language/identifier-resolution | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 3 | 0 | 6 |
| test/language/identifiers | 84 | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 116 | 60 |
| test/language/import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 125 |
| test/language/import/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 17 |
| test/language/import/import-bytes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/import/import-defer | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 103 |
| test/language/import/import-defer/deferred-namespace-object | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/import/import-defer/errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/import/import-defer/errors/get-other-while-dep-evaluating | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-other-while-dep-evaluating-async | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-other-while-evaluating | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-other-while-evaluating-async | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-self-while-defer-evaluating | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-self-while-evaluating-async | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/module-throws | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/import/import-defer/errors/resolution-error | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/syntax-error | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-sync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/import/import-defer/evaluation-top-level-await | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/import/import-defer/evaluation-top-level-await/async-cycle-dependency-of-deferred-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/flattening-order | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/import-defer-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/import-defer-transitive-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/sync-dependency-of-deferred-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-triggers | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 70 |
| test/language/import/import-defer/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |
| test/language/keywords | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 0 |
| test/language/line-terminators | 15 | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 17 | 0 |
| test/language/literals | 154 | 0 | 8 | 0 | 28 | 0 | 0 | 0 | 273 | 73 |
| test/language/literals/bigint | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 59 |
| test/language/literals/bigint/numeric-separators | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 46 |
| test/language/literals/boolean | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/literals/null | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/literals/numeric | 90 | 0 | 8 | 0 | 1 | 0 | 0 | 0 | 56 | 2 |
| test/language/literals/numeric/numeric-separators | 30 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 33 | 0 |
| test/language/literals/regexp | 28 | 0 | 0 | 0 | 24 | 0 | 0 | 0 | 188 | 0 |
| test/language/literals/regexp/named-groups | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 54 | 0 |
| test/language/literals/string | 32 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 26 | 12 |
| test/language/module-code | 280 | 1 | 73 | 0 | 21 | 0 | 0 | 1 | 155 | 68 |
| test/language/module-code/ambiguous-export-bindings | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 |
| test/language/module-code/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 13 |
| test/language/module-code/namespace | 24 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 13 |
| test/language/module-code/namespace/internals | 22 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 13 |
| test/language/module-code/source-phase-import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/module-code/top-level-await | 165 | 0 | 38 | 0 | 19 | 0 | 0 | 0 | 8 | 21 |
| test/language/module-code/top-level-await/syntax | 142 | 0 | 35 | 0 | 15 | 0 | 0 | 0 | 5 | 14 |
| test/language/punctuators | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 10 | 0 |
| test/language/reserved-words | 12 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 13 | 0 |
| test/language/rest-parameters | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/source-text | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statementList | 40 | 0 | 0 | 0 | 40 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements | 2607 | 0 | 452 | 0 | 566 | 0 | 0 | 1 | 819 | 4954 |
| test/language/statements/async-function | 33 | 0 | 1 | 0 | 3 | 0 | 0 | 0 | 27 | 10 |
| test/language/statements/async-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/async-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/async-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/async-generator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 301 |
| test/language/statements/async-generator/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 186 |
| test/language/statements/async-generator/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/async-generator/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/async-generator/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/await-using | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 98 |
| test/language/statements/await-using/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 36 |
| test/language/statements/block | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 10 | 6 |
| test/language/statements/block/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/statements/break | 8 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 10 | 1 |
| test/language/statements/class | 1018 | 0 | 180 | 0 | 236 | 0 | 0 | 0 | 231 | 2754 |
| test/language/statements/class/accessor-name-inst | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/accessor-name-static | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/arguments | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/async-gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/statements/class/async-gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/statements/class/async-gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-method | 9 | 0 | 4 | 0 | 2 | 0 | 0 | 0 | 12 | 5 |
| test/language/statements/class/async-method-static | 13 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 12 | 5 |
| test/language/statements/class/async-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/decorator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/decorator/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/decorator/syntax/class-valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/statements/class/decorator/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/definition | 37 | 0 | 5 | 0 | 7 | 0 | 0 | 0 | 16 | 0 |
| test/language/statements/class/dstr | 560 | 0 | 104 | 0 | 32 | 0 | 0 | 0 | 48 | 1176 |
| test/language/statements/class/elements | 62 | 0 | 2 | 0 | 171 | 0 | 0 | 0 | 85 | 1265 |
| test/language/statements/class/elements/async-gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/statements/class/elements/async-gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/statements/class/elements/async-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/elements/async-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/elements/evaluation-error | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/elements/gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/elements/gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/elements/private-accessor-name | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/statements/class/elements/private-methods | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/elements/syntax | 11 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 27 | 209 |
| test/language/statements/class/elements/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 27 | 195 |
| test/language/statements/class/elements/syntax/early-errors/delete | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 96 |
| test/language/statements/class/elements/syntax/early-errors/invalid-names | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/statements/class/elements/syntax/valid | 11 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 14 |
| test/language/statements/class/gen-method | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/statements/class/gen-method-static | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/statements/class/gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/method | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/statements/class/method-static | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/statements/class/method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/name-binding | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/strict-mode | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/class/subclass | 60 | 0 | 24 | 0 | 14 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/subclass-builtins | 13 | 0 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 17 |
| test/language/statements/class/subclass/builtin-objects | 31 | 0 | 19 | 0 | 14 | 0 | 0 | 0 | 0 | 6 |
| test/language/statements/class/subclass/builtin-objects/Array | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/ArrayBuffer | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Boolean | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/DataView | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Date | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Error | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Function | 0 | 0 | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/GeneratorFunction | 0 | 0 | 2 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Map | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/NativeError | 8 | 0 | 4 | 0 | 6 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Number | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Object | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Promise | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Proxy | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/RegExp | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Set | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/String | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Symbol | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/TypedArray | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/WeakMap | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/WeakSet | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/super | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/syntax | 9 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| test/language/statements/class/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/statements/const | 85 | 0 | 13 | 0 | 11 | 0 | 0 | 0 | 24 | 3 |
| test/language/statements/const/dstr | 70 | 0 | 13 | 0 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/statements/const/syntax | 6 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 18 | 0 |
| test/language/statements/continue | 11 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 10 | 2 |
| test/language/statements/debugger | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/do-while | 9 | 0 | 3 | 0 | 6 | 0 | 0 | 0 | 15 | 3 |
| test/language/statements/empty | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/expression | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/for | 261 | 0 | 45 | 0 | 19 | 0 | 0 | 0 | 47 | 13 |
| test/language/statements/for-await-of | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1234 |
| test/language/statements/for-in | 1 | 0 | 0 | 0 | 45 | 0 | 0 | 0 | 57 | 16 |
| test/language/statements/for-in/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 32 | 1 |
| test/language/statements/for-of | 447 | 0 | 57 | 0 | 93 | 0 | 0 | 0 | 83 | 71 |
| test/language/statements/for-of/dstr | 354 | 0 | 55 | 0 | 81 | 0 | 0 | 0 | 56 | 23 |
| test/language/statements/for/dstr | 216 | 0 | 39 | 0 | 12 | 0 | 0 | 0 | 18 | 0 |
| test/language/statements/function | 218 | 0 | 56 | 0 | 35 | 0 | 0 | 0 | 46 | 96 |
| test/language/statements/function/dstr | 140 | 0 | 26 | 0 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/statements/function/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/statements/function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/generators | 174 | 0 | 27 | 0 | 13 | 0 | 0 | 0 | 32 | 20 |
| test/language/statements/generators/dstr | 140 | 0 | 26 | 0 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/statements/generators/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/generators/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/generators/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/if | 13 | 0 | 3 | 0 | 9 | 0 | 0 | 0 | 35 | 9 |
| test/language/statements/labeled | 0 | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 11 | 8 |
| test/language/statements/let | 93 | 0 | 13 | 0 | 10 | 0 | 0 | 0 | 25 | 4 |
| test/language/statements/let/dstr | 70 | 0 | 13 | 0 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/statements/let/syntax | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 | 1 |
| test/language/statements/return | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 10 | 1 |
| test/language/statements/switch | 8 | 0 | 7 | 0 | 22 | 0 | 0 | 0 | 54 | 20 |
| test/language/statements/switch/syntax | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 48 | 15 |
| test/language/statements/switch/syntax/redeclaration | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 48 | 15 |
| test/language/statements/throw | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/try | 118 | 0 | 23 | 0 | 22 | 0 | 0 | 0 | 26 | 12 |
| test/language/statements/try/dstr | 70 | 0 | 13 | 0 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/statements/using | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 80 |
| test/language/statements/using/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 37 |
| test/language/statements/variable | 78 | 0 | 18 | 0 | 23 | 0 | 0 | 1 | 45 | 13 |
| test/language/statements/variable/dstr | 70 | 0 | 13 | 0 | 4 | 0 | 0 | 0 | 6 | 4 |
| test/language/statements/while | 9 | 0 | 3 | 0 | 7 | 0 | 0 | 0 | 14 | 5 |
| test/language/statements/with | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 5 | 174 |
| test/language/types | 72 | 0 | 5 | 0 | 8 | 0 | 0 | 5 | 11 | 12 |
| test/language/types/boolean | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/types/list | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/types/null | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/types/number | 15 | 0 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/types/object | 10 | 0 | 1 | 0 | 2 | 0 | 0 | 4 | 0 | 2 |
| test/language/types/reference | 17 | 0 | 1 | 0 | 2 | 0 | 0 | 1 | 2 | 6 |
| test/language/types/string | 14 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/types/undefined | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/white-space | 45 | 0 | 0 | 0 | 16 | 0 | 0 | 0 | 6 | 0 |

## Failures and exclusions requiring inspection

| Path | Category | Actual | Expected | Node module |
| --- | --- | --- | --- | --- |
| test/built-ins/Array/from/elements-deleted-after.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/from/source-array-boundary.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/prototype/every/15.4.4.16-7-c-iii-27.js | module-incompatible | throw:{"message":"[11].every(callbackfn) !== true"} (Test262Error) | normal completion | throw:{"message":"[11].every(callbackfn) !== true"} (Test262Error) |
| test/built-ins/Array/prototype/filter/15.4.4.20-9-c-iii-28.js | module-incompatible | throw:{"message":"newArr.length Expected SameValue(«0», «1») to be true"} (Test262Error) | normal completion | throw:{"message":"newArr.length Expected SameValue(«0», «1») to be true"} (Test262Error) |
| test/built-ins/Array/prototype/methods-called-as-functions.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/prototype/some/15.4.4.17-7-c-iii-26.js | module-incompatible | throw:{"message":"[11].some(callbackfn) !== true"} (Test262Error) | normal completion | throw:{"message":"[11].some(callbackfn) !== true"} (Test262Error) |
| test/built-ins/Error/prototype/toString/called-as-function.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Function/S15.3_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Function/S15.3_A3_T2.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-177.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-203.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-228.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-256.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-291.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-300.js | module-incompatible | throw:{"message":"Expected a TypeError to be thrown but no exception was thrown at all"} (Test262Error) | normal completion | throw:{"message":"Expected a TypeError to be thrown but no exception was thrown at all"} (Test262Error) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-137.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-188.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-216.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-151.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-177.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-202.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-230.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-260.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-4-625gs.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-10.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-11.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-178.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-179.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-180.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-4.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-5.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-6.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-7.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-8.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-9.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptors/tamper-with-global-object.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getPrototypeOf/15.2.3.2-2-30.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/isExtensible/15.2.3.13-2-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/isExtensible/15.2.3.13-2-29.js | module-incompatible | throw:{"message":"Object.isExtensible(this) !== true"} (Test262Error) | normal completion | throw:{"message":"Object.isExtensible(this) !== true"} (Test262Error) |
| test/built-ins/Object/isFrozen/15.2.3.12-3-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/isSealed/15.2.3.11-4-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/S15.2_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Promise/try/avoids-wrap-for-subclass.js | module-incompatible | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) |
| test/built-ins/Promise/try/avoids-wrap.js | module-incompatible | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) |
| test/built-ins/RegExp/character-class-escape-non-whitespace.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/CharacterClassEscapes/character-class-digit-class-escape-negative-cases.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/CharacterClassEscapes/character-class-non-digit-class-escape-positive-cases.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/CharacterClassEscapes/character-class-non-whitespace-class-escape-positive-cases.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/CharacterClassEscapes/character-class-non-word-class-escape-positive-cases.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/CharacterClassEscapes/character-class-whitespace-class-escape-negative-cases.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/CharacterClassEscapes/character-class-word-class-escape-negative-cases.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Alphabetic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Any.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/ASCII_Hex_Digit.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/ASCII.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Assigned.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Bidi_Control.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Bidi_Mirrored.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Case_Ignorable.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Cased.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Changes_When_Casefolded.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Changes_When_Casemapped.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Changes_When_Lowercased.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Changes_When_NFKC_Casefolded.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Changes_When_Titlecased.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Changes_When_Uppercased.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Dash.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Default_Ignorable_Code_Point.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Deprecated.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Diacritic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Emoji_Component.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Emoji_Modifier_Base.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Emoji_Modifier.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Emoji_Presentation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Emoji.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Extended_Pictographic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Extender.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Cased_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Close_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Connector_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Control.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Currency_Symbol.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Dash_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Decimal_Number.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Enclosing_Mark.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Final_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Format.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Initial_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Letter_Number.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Line_Separator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Lowercase_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Mark.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Math_Symbol.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Modifier_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Modifier_Symbol.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Nonspacing_Mark.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Number.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Open_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Other_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Other_Number.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Other_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Other_Symbol.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Other.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Paragraph_Separator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Private_Use.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Separator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Space_Separator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Spacing_Mark.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Surrogate.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Symbol.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Titlecase_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Unassigned.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/General_Category_-_Uppercase_Letter.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Grapheme_Base.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Grapheme_Extend.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Hex_Digit.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/ID_Continue.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/ID_Start.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Ideographic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/IDS_Binary_Operator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/IDS_Trinary_Operator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Join_Control.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Logical_Order_Exception.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Lowercase.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Math.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Noncharacter_Code_Point.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Pattern_Syntax.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Pattern_White_Space.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Quotation_Mark.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Radical.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Regional_Indicator.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Adlam.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Ahom.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Anatolian_Hieroglyphs.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Arabic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Armenian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Avestan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Balinese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Bamum.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Bassa_Vah.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Batak.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Bengali.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Beria_Erfe.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Bhaiksuki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Bopomofo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Brahmi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Braille.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Buginese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Buhid.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Canadian_Aboriginal.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Carian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Caucasian_Albanian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Chakma.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Cham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Cherokee.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Chorasmian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Common.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Coptic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Cuneiform.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Cypriot.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Cypro_Minoan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Cyrillic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Deseret.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Devanagari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Dives_Akuru.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Dogra.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Duployan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Egyptian_Hieroglyphs.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Elbasan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Elymaic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Ethiopic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Garay.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Georgian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Glagolitic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Gothic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Grantha.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Greek.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Gujarati.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Gunjala_Gondi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Gurmukhi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Gurung_Khema.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Han.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Hangul.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Hanifi_Rohingya.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Hanunoo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Hatran.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Hebrew.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Hiragana.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Imperial_Aramaic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Inherited.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Inscriptional_Pahlavi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Inscriptional_Parthian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Javanese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Kaithi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Kannada.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Katakana.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Kawi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Kayah_Li.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Kharoshthi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Khitan_Small_Script.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Khmer.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Khojki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Khudawadi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Kirat_Rai.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Lao.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Latin.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Lepcha.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Limbu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Linear_A.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Linear_B.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Lisu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Lycian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Lydian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Mahajani.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Makasar.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Malayalam.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Mandaic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Manichaean.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Marchen.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Masaram_Gondi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Medefaidrin.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Meetei_Mayek.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Mende_Kikakui.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Meroitic_Cursive.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Meroitic_Hieroglyphs.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Miao.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Modi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Mongolian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Mro.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Multani.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Myanmar.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Nabataean.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Nag_Mundari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Nandinagari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_New_Tai_Lue.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Newa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Nko.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Nushu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Nyiakeng_Puachue_Hmong.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Ogham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Ol_Chiki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Ol_Onal.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Hungarian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Italic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_North_Arabian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Permic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Persian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Sogdian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_South_Arabian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Turkic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Old_Uyghur.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Oriya.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Osage.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Osmanya.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Pahawh_Hmong.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Palmyrene.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Pau_Cin_Hau.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Phags_Pa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Phoenician.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Psalter_Pahlavi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Rejang.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Runic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Samaritan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Saurashtra.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sharada.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Shavian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Siddham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sidetic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_SignWriting.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sinhala.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sogdian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sora_Sompeng.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Soyombo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sundanese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Sunuwar.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Syloti_Nagri.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Syriac.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tagalog.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tagbanwa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tai_Le.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tai_Tham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tai_Viet.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tai_Yo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Takri.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tamil.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tangsa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tangut.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Telugu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Thaana.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Thai.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tibetan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tifinagh.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tirhuta.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Todhri.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tolong_Siki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Toto.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Tulu_Tigalari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Ugaritic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Unknown.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Vai.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Vithkuqi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Wancho.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Warang_Citi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Yezidi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Yi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_-_Zanabazar_Square.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Adlam.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Ahom.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Anatolian_Hieroglyphs.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Arabic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Armenian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Avestan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Balinese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Bamum.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Bassa_Vah.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Batak.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Bengali.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Beria_Erfe.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Bhaiksuki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Bopomofo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Brahmi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Braille.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Buginese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Buhid.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Canadian_Aboriginal.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Carian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Caucasian_Albanian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Chakma.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Cham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Cherokee.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Chorasmian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Common.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Coptic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Cuneiform.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Cypriot.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Cypro_Minoan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Cyrillic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Deseret.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Devanagari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Dives_Akuru.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Dogra.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Duployan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Egyptian_Hieroglyphs.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Elbasan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Elymaic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Ethiopic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Garay.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Georgian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Glagolitic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Gothic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Grantha.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Greek.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Gujarati.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Gunjala_Gondi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Gurmukhi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Gurung_Khema.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Han.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Hangul.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Hanifi_Rohingya.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Hanunoo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Hatran.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Hebrew.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Hiragana.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Imperial_Aramaic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Inherited.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Inscriptional_Pahlavi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Inscriptional_Parthian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Javanese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Kaithi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Kannada.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Katakana.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Kawi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Kayah_Li.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Kharoshthi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Khitan_Small_Script.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Khmer.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Khojki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Khudawadi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Kirat_Rai.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Lao.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Latin.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Lepcha.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Limbu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Linear_A.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Linear_B.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Lisu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Lycian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Lydian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Mahajani.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Makasar.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Malayalam.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Mandaic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Manichaean.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Marchen.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Masaram_Gondi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Medefaidrin.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Meetei_Mayek.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Mende_Kikakui.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Meroitic_Cursive.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Meroitic_Hieroglyphs.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Miao.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Modi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Mongolian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Mro.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Multani.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Myanmar.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Nabataean.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Nag_Mundari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Nandinagari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_New_Tai_Lue.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Newa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Nko.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Nushu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Nyiakeng_Puachue_Hmong.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Ogham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Ol_Chiki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Ol_Onal.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Hungarian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Italic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_North_Arabian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Permic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Persian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Sogdian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_South_Arabian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Turkic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Old_Uyghur.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Oriya.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Osage.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Osmanya.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Pahawh_Hmong.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Palmyrene.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Pau_Cin_Hau.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Phags_Pa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Phoenician.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Psalter_Pahlavi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Rejang.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Runic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Samaritan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Saurashtra.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sharada.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Shavian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Siddham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sidetic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_SignWriting.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sinhala.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sogdian.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sora_Sompeng.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Soyombo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sundanese.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Sunuwar.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Syloti_Nagri.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Syriac.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tagalog.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tagbanwa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tai_Le.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tai_Tham.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tai_Viet.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tai_Yo.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Takri.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tamil.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tangsa.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tangut.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Telugu.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Thaana.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Thai.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tibetan.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tifinagh.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tirhuta.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Todhri.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tolong_Siki.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Toto.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Tulu_Tigalari.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Ugaritic.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Unknown.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Vai.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Vithkuqi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Wancho.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Warang_Citi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Yezidi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Yi.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Script_Extensions_-_Zanabazar_Square.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Sentence_Terminal.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Soft_Dotted.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Terminal_Punctuation.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Unified_Ideograph.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Uppercase.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/Variation_Selector.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/White_Space.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/XID_Continue.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/property-escapes/generated/XID_Start.js | resource-limit | wall time exceeded 20000ms |  |  |
| test/built-ins/RegExp/prototype/toString/called-as-function.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/String/prototype/match/cstm-matcher-on-boolean-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/match/cstm-matcher-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/match/cstm-matcher-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/matchAll/cstm-matchall-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/matchAll/cstm-matchall-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/replace/cstm-replace-on-boolean-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/replace/cstm-replace-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/replace/cstm-replace-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/replaceAll/cstm-replaceall-on-boolean-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/replaceAll/cstm-replaceall-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/replaceAll/cstm-replaceall-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/search/cstm-search-on-boolean-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/search/cstm-search-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/search/cstm-search-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/split/cstm-split-on-boolean-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/split/cstm-split-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/split/cstm-split-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/S15.5.1.1_A1_T9.js | module-incompatible | throw:{"message":"#2: toString=function(){return \"__THIS__\";}; __str = String(this); __str === \"__THIS__\". Actual: __str ===undefined"} (Test262Error) | normal completion | throw:{"message":"#2: toString=function(){return \"__THIS__\";}; __str = String(this); __str === \"__THIS__\". Actual: __str ===undefined"} (Test262Error) |
| test/language/comments/S7.4_A1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/comments/S7.4_A2_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/postfix-decrement/S11.3.2_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/postfix-increment/S11.3.1_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/prefix-decrement/S11.4.5_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/prefix-increment/S11.4.4_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/property-accessors/S11.2.1_A4_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/this/11.1.1-1.js | module-incompatible | throw:{"message":"Expected SameValue(«undefined», «undefined») to be false"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«undefined», «undefined») to be false"} (Test262Error) |
| test/language/expressions/typeof/built-in-exotic-objects-no-call.js | module-incompatible | throw:{"message":"typeof this === \"object\" Expected SameValue(«\"undefined\"», «\"object\"») to be true"} (Test262Error) | normal completion | throw:{"message":"typeof this === \"object\" Expected SameValue(«\"undefined\"», «\"object\"») to be true"} (Test262Error) |
| test/language/expressions/typeof/get-value.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/function-code/10.4.3-1-64-s.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/function-code/10.4.3-1-65-s.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/decl-lex-configurable-global.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/decl-lex-restricted-global.js | module-incompatible | normal completion | throw SyntaxError | normal completion |
| test/language/global-code/decl-lex.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/script-decl-func-err-non-configurable.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/script-decl-lex-restricted-global.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/unscopables-ignored.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/assign-to-global-undefined.js | module-incompatible | throw:error:"TypeError" (TypeError) | throw ReferenceError | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/S11.1.2_A1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/unscopables.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-export-star-as-from-and-import-star-as-and-export.js | module-incompatible | throw:error:"SyntaxError" (SyntaxError) | normal completion | throw:error:"ReferenceError" (ReferenceError) |
| test/language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-import-star-as-and-export.js | fail | throw:error:"SyntaxError" (SyntaxError) | normal completion | normal completion |
| test/language/punctuators/S7.7_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/statements/variable/S12.2_A11.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T2.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T3.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T4.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/reference/S8.7.2_A3.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |

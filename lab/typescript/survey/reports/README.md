# Survey summary

The pinned corpora contain 1107 exported callables. Counts below measure callable dependency probes; typing and generation run independently. [Coverage](coverage.md) explains the inventory and [run.json](run.json) records provenance.

| Stage | Accepted callables |
| --- | --- |
| frontend | 959 |
| typedFrontend | 345 |
| typechecker | 140 |
| generator | 27 |
| verify | 27 |

## Ranked first blockers per stage

The five most frequent first diagnostics are ranked per stage. Each callable contributes its first diagnostic at that stage, including independent generator failures after a typing rejection. Unreached stages contribute no diagnostic.

### frontend

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 47 | assignment-style class field initialization is unsupported |
| 2 | 25 | unsupported modifier public |
| 3 | 17 | private names are unsupported |
| 4 | 15 | unsupported statement ForInStatement |
| 5 | 14 | Cannot find module './map' or its corresponding type declarations. |

### typedFrontend

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 73 | classes are unsupported in typed code |
| 2 | 72 | conditional types are unsupported in typed code |
| 3 | 63 | constrained type parameters are unsupported in typed code |
| 4 | 61 | mapped types are unsupported in typed code |
| 5 | 49 | type 'ArrayLike<T>' from the standard library is unsupported in typed code |

### typechecker

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 23 | regular expressions are unsupported in typed code |
| 2 | 12 | type 'typeof Array' is not a function type |
| 3 | 11 | 'new' of 'Array' is unsupported in typed code |
| 4 | 9 | argument 1: type 'unknown' is not assignable to type 'number' |
| 5 | 7 | the declaration of 'result' shadows a binding in scope; typed code does not shadow bindings |

### generator

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 379 | verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays |
| 2 | 115 | unsupported expression CallExpression |
| 3 | 89 | verification requires named function declarations, const arrows, classes, imports, interfaces and type aliases |
| 4 | 65 | generic classes are unsupported |
| 5 | 64 | records have fixed fields |

### verify

No first diagnostics.

/**
 * The contract vocabulary of leap's TypeScript verifier, for the expressions of `@requires`, `@ensures`, `@invariant` and `@decreases` tags. The checker binds `result` in each `@ensures` to the function's return type, and the bound variable of each `forall` and `exists` to `number`.
 */

/** The value of `value` when the function was called. */
declare function old<T>(value: T): T;

/** `body` holds for every natural number `i` satisfying `range`. */
declare function forall(i: number, range: boolean, body: boolean): boolean;

/** `body` holds for some natural number `i` satisfying `range`. */
declare function exists(i: number, range: boolean, body: boolean): boolean;

/** `a` and `b` are the same value: equal primitives, with `Object.is` on numbers, or arrays and records with the same elements and fields. */
declare function same<T>(a: T, b: T): boolean;

/** `a` and `b` contain the same elements, each as often, in any order. */
declare function permutation<T>(a: readonly T[], b: readonly T[]): boolean;

/** The number of consumed elements at the head of a `for-of` loop. */
declare const iteration: number;

/** The elements of `a` occur in `b` in the same order: `a` is `b` with some elements removed. */
declare function subsequence<T>(a: readonly T[], b: readonly T[]): boolean;
/** The value of an expression at entry to its annotated loop. */
declare function snapshot<T>(value: T): T;
/** In an `@ensures` of a function that may throw, whether the call threw; `result` is the returned value when it did not. */
declare const thrown: boolean;

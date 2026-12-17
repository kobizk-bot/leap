# Macro-scope parity

Hygienic names (`n._@.M.<ctx>._hygCtx._hyg.N`) are byte-equal to stock's when leap's elaboration takes the macro scopes Lean's takes, in the same quotation contexts. Native elaborators that stand for Lean code (derive handlers, constructions, the syntax commands, macro-expanded commands) take the scopes of the Lean steps they replace. `bench/gate/stock-olean.sh`'s `mathlib` case checks the effect: over a toolchain set of the revision's own Lean core every module of its closure converts from stock's `.olean`.

## Goals

Compatibility: byte-equal hygienic names, so that stock `.olean` files mentioning them mix and features that need equal names across stock and leap work.

## Where leap still differs

- Native tactics standing for Lean macros (`get_elem_tactic`, `trivial`) take none of the scopes of the macro's expansion and of the alternatives Lean tries: `getElem v i (by get_elem_tactic)` takes 24 against Lean's 32, `v[3]` 78 against 179. `xs[i]`'s notation takes one scope where Lean tries two macros (the slice notation's first). Lean core's `BitVec.reduceGetElem` registrations (`_regBuiltin…declare_N`) differ by these.
- `omega` takes two scopes more than Lean's.
- A module's macro on the application kind is tried twice per application, once in Lean.
- A `scoped` command outside a namespace (an error) takes two scopes fewer.

These shift only hygienic names made later in the same quotation context (inside a proof, the declaration's). Lean core's built-in registrations also differ in their declaration-name-generator index (`_regBuiltin.X.declare_N`), which is no macro scope; only module initializers mention them.

## Builds on

The mixing rule for stock `.olean` files ([`leap build`](leap-build.md)).

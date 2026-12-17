# Number validation

Run `./test/number/run.sh` from the semantics directory. This generates the Node vectors, compiles the two Lake executables, and runs both suites. Node 26 and the project's Lean toolchain are required. The generated `vectors.tsv` is ignored by Git.

`numberHardware` compares exact-rational `add`, `sub`, `mul`, and `div` against `Float.ofBits`/`Float.toBits` on a cross product of boundary values and 100,000 deterministic random pairs per operation. It checks `sqrt` on the same boundary values and random patterns, with and without the sign bit, and checks exact rational round-trips for finite inputs. NaN payload differences are ignored; signed zeros must agree bit-for-bit.

`numberNode` checks Node-generated vectors for remainder, ToInt32/ToUint32, bitwise operations, shifts, Math functions, exponentiation's specified and implementation-approximated cases, shortest decimal strings, and StringToNumber, and source NumericLiteral conversion. Inputs include random binary64 patterns, subnormal and overflow boundaries, decimal halfway cases, lone UTF-16 surrogates, whitespace, radix literals, invalid syntax, and large decimal exponents. Generated vectors use decimal integers for bit patterns and comma-separated UTF-16 units for strings.

`JS.Number.Proofs` contains kernel-checked integer and rounding lemmas, including exact conversion through ±2^53, arithmetic, comparisons, floor, exact-quotient division, and quantizer floor preservation. Multiplication lemmas account for negative zero; `lake build` checks them without `sorry`, axioms, or `native_decide`.

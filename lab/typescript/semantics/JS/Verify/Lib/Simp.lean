import Lean

/-- Simplification rules for generated TypeScript models and their contracts. -/
register_simp_attr ts_simp

/-- Proven bridges from contract specification models to canonical library predicates. -/
register_simp_attr ts_predicate

/-- Index steps: a counter's successor as a natural index, the prefix up to it and the reads and writes at it. -/
register_simp_attr ts_step

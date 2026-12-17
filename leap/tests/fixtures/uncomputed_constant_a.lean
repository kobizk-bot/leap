/-! `pick`'s closed term `loop ()` never terminates: Lean's interpreter computes it only when `pick true` runs. -/

partial def loop (u : Unit) : Nat := loop u

def pick (b : Bool) : Nat := if b then loop () else 0

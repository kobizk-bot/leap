import JS.Shallow.Expr

namespace JS.Shallow
open JS.Logic
variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- Unary plus and minus on numeric primitives, preserving binary64 zero signs. -/
theorem pure_nunary {α : Type} [Numeric α] {e : Expr} {f : σ → Option α}
    (h : SimPure Δ scs e f) (negative : Bool) :
    SimPure Δ scs (.unary (if negative then .neg else .plus) e)
      (fun s => (f s).map fun a => if negative then Number.neg (Numeric.toNum a) else Numeric.toNum a) := by
  intro L E es s st out hr hout
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hout
  have he := (h L E es s st a hr ha).1
  refine ⟨?_, trivial⟩
  cases negative <;> simp [evalP, he, unaryQ, Numeric.toNumberP_enc, Enc.enc]
end JS.Shallow

-- Controlled feature probes; each declaration is exported with its full closure.
namespace Coverage

-- Control: no inductives, reduction, or imported proof dependencies.
theorem identity (p : Prop) (h : p) : p := h

-- Quotient reduction and quotient equality exercise distinct kernel operations.
def quotientValue (q : Quot (fun (_ _ : Bool) => True)) : Bool :=
  Quot.lift (fun (_ : Bool) => true) (fun _ _ _ => rfl) q

theorem quotientReduction : quotientValue (Quot.mk _ false) = true := rfl

theorem quotientEquality :
    Quot.mk (fun (_ _ : Bool) => True) false = Quot.mk _ true :=
  Quot.sound True.intro

-- A recursive indexed family whose recursive field has a different index.
inductive Chain : Bool → Prop where
  | base : Chain false
  | step {b : Bool} : Chain b → Chain true

theorem chainIndex (b : Bool) (h : Chain b) : b = false ∨ b = true := by
  cases h with
  | base => exact Or.inl rfl
  | step _ => exact Or.inr rfl

-- These proof terms require function eta and structure eta during conversion.
theorem functionEta (f : Bool → Bool) : (fun x => f x) = f := rfl

theorem structureEta (pair : Bool × Bool) : (pair.1, pair.2) = pair := rfl

end Coverage

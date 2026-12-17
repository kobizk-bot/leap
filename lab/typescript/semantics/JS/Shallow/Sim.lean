import JS.Shallow.Rep
import JS.Shallow.Pure

/-!
# Simulation judgments

`SimPure Δ scs e f`: in every state the scopes `scs` represent, where the shallow expression `f`
has a value, the deep expression `e` evaluates without effects to its encoding (`evalP`).

`Sim Δ scs st m scsN A`: from every state the scopes `scs` represent where the shallow
statement `m` is not stuck, the deep statement `st` completes the way `m` does: normally in a
state that `scsN` represents, or by `break`, `continue` or `return` in a state that scopes
satisfying `A` represent, returning the encoding of the shallow return value, or throwing where
that value stands for a thrown exception. `Sims` is the same
for statement lists.

Each construct has one lemma that derives the judgment of a statement from those of its parts;
a function body's judgment is a tree of these lemmas.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## Encodings of shallow values -/

/-- The deep value of a shallow scalar, and the representation invariant of its type. -/
class Enc (α : Type) where
  enc : α → Value
  ok : α → Prop

instance : Enc Number := ⟨.number, fun _ => True⟩
instance : Enc Int := ⟨fun k => .number (.ofInt k), fun k => k.natAbs ≤ 2^53⟩
instance : Enc Bool := ⟨.bool, fun _ => True⟩
instance : Enc JSString := ⟨.string, fun _ => True⟩
/-- The value of a call of a function without a result. -/
instance : Enc Unit := ⟨fun _ => .undefined, fun _ => True⟩
/-- An integer or `null`, the values of `number | null`. -/
instance : Enc (Option Int) := ⟨fun | some k => .number (.ofInt k) | none => .null,
  fun | some k => k.natAbs ≤ 2^53 | none => True⟩

/-- A primitive type of array elements. -/
class Prim (α : Type) extends Enc α where
  prim : ∀ a l, enc a ≠ .object l
  okay : ∀ a, ok a

instance : Prim Number := { prim := fun _ _ h => (by cases h), okay := fun _ => trivial }
instance : Prim Bool := { prim := fun _ _ h => (by cases h), okay := fun _ => trivial }
instance : Prim JSString := { prim := fun _ _ h => (by cases h), okay := fun _ => trivial }

/-- An array read: `undefined` outside the array. -/
instance {α : Type} [Prim α] : Enc (Option α) := ⟨fun | some a => Enc.enc a | none => .undefined, fun _ => True⟩

theorem Prim.valid {α : Type} [Prim α] (a : α) (st : State) : (Enc.enc a).Valid st := by
  cases h : (Enc.enc a : Value) with
  | object l => exact absurd h (Prim.prim a l)
  | _ => trivial

/-- A record type: its values are the data properties of a record object. -/
class Record (α : Type) where
  fields : α → Fields

/-- A scalar type of variables. -/
class Slotted (α : Type) extends Enc α where
  toS : α → SVal
  enc_toS : ∀ a l, (toS a).enc l = enc a
  ok_iff : ∀ a, (toS a).Ok ↔ ok a
  scalar : ∀ a, (toS a).isObj = false

instance : Slotted Number := ⟨.num, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => rfl⟩
instance : Slotted Int := ⟨.int, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => rfl⟩
instance : Slotted Bool := ⟨.bool, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => rfl⟩
instance : Slotted JSString := ⟨.str, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => rfl⟩

/-- An object type of variables other than classes: arrays of primitives, records and arrays of
records. -/
class Shape (α : Type) where
  toS : α → SVal
  obj : ∀ a, (toS a).isObj = true
  flat : ∀ a st l, (toS a).inner st l = []
  noInst : ∀ a fs, toS a ≠ .inst fs
  noFrozen : ∀ a st l, (toS a).frozen st l = []

instance {α : Type} [Prim α] : Shape (Array α) :=
  ⟨fun a => .arr (a.toList.map Enc.enc), fun _ => rfl, fun _ _ _ => rfl, fun _ _ h => (by cases h), fun _ _ _ => rfl⟩

/-- A record, as a variable's value. -/
instance (priority := low) Record.shape {α : Type} [Record α] : Shape α :=
  ⟨fun a => .record (Record.fields a), fun _ => rfl, fun _ _ _ => rfl, fun _ _ h => (by cases h), fun _ _ _ => rfl⟩

/-- An array of records, as a variable's value. -/
instance (priority := low) Record.arrayShape {α : Type} [Record α] : Shape (Array α) :=
  ⟨fun a => .records (a.toList.map Record.fields), fun _ => rfl, fun _ _ _ => rfl, fun _ _ h => (by cases h), fun _ _ _ => rfl⟩

/-- How a returned value relates to the deep value of the call, from the call's state `s₀`, with
the locations `ps` of the object parameters and the final state: a scalar is its encoding; an
object is at a location allocated by the call or at a parameter's, holding its contents. A
value that stands for a thrown exception (`thrown`) is not returned. -/
class Ret (ρ : Type) where
  rel : State → List Loc → ρ → Value → State → Prop
  mono : ∀ s₀ ps ps' r v st, (∀ l ∈ ps, s₀.objs.size ≤ l ∨ l ∈ ps') → rel s₀ ps r v st → rel s₀ ps' r v st
  thrown : ρ → Prop

/-- The relation of a scalar. -/
@[reducible] def Ret.scalar {ρ : Type} [Enc ρ] : Ret ρ :=
  ⟨fun _ _ r v _ => v = Enc.enc r ∧ Enc.ok r, fun _ _ _ _ _ _ _ h => h, fun _ => False⟩

/-- The relation of an object. -/
@[reducible] def Ret.object {ρ : Type} [Shape ρ] : Ret ρ :=
  ⟨fun s₀ ps r v st => ∃ l, v = .object l ∧ (Shape.toS r).Holds st l ∧ (s₀.objs.size ≤ l ∨ l ∈ ps),
    fun _ _ _ _ _ _ hps ⟨l, hv, hh, hl⟩ => ⟨l, hv, hh, by
      rcases hl with hl | hl
      · exact .inl hl
      · exact hps l hl⟩, fun _ => False⟩

instance : Ret Number := Ret.scalar
instance : Ret Int := Ret.scalar
instance : Ret Bool := Ret.scalar
instance : Ret JSString := Ret.scalar
instance : Ret Unit := Ret.scalar
instance : Ret (Option Int) := Ret.scalar
/-- A Number result of `number | null`: `none` is `null`, unlike an array read's `undefined`. -/
def NullNum : Type := Option Number
instance : Enc NullNum := ⟨fun | some n => .number n | none => .null, fun _ => True⟩
instance : Ret NullNum := Ret.scalar
instance : Ret (Option Number) := (inferInstance : Ret NullNum)
instance (priority := low) {α : Type} [Shape α] : Ret α := Ret.object

/-- An object or `undefined`, the values of `T | undefined` for an object type `T`. -/
instance {α : Type} [Shape α] : Ret (Option α) where
  rel s₀ ps r v st := match r with
    | some a => Ret.rel (self := Ret.object) s₀ ps a v st
    | none => v = .undefined
  mono s₀ ps ps' r v st hps h := by
    cases r with
    | some a => exact Ret.mono (self := Ret.object) s₀ ps ps' a v st hps h
    | none => exact h
  thrown _ := False

/-- The completion of a call of a function that may throw: a returned value, or a thrown
exception. -/
inductive Thrown (α : Type) where
  | ret (a : α)
  | throw
  deriving DecidableEq, Inhabited

instance {α : Type} [Ret α] : Ret (Thrown α) where
  rel s₀ ps r v st := match r with
    | .ret a => Ret.rel s₀ ps a v st
    | .throw => False
  mono s₀ ps ps' r v st hps h := by
    cases r with
    | ret a => exact Ret.mono s₀ ps ps' a v st hps h
    | throw => exact h
  thrown r := r = .throw

section judgments

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ]

/-- The deep postcondition of a statement whose shallow outcome is `r`. -/
def outPost (Δ : Fn ν) (Es : List EnvLoc) (scsN : List (Scope ν)) (A : List (Scope ν) → Prop) :
    Res σ ρ Unit → StmtPost
  | .ok () s' => ⟨fun st' => Rep Δ Es scsN s' st', fun _ _ => False, fun _ _ => False, fun _ _ => False,
      fun _ _ => False⟩
  | .brk l s' => ⟨fun _ => False, fun _ _ => False, fun l' st' => l' = l ∧ ∃ scs', A scs' ∧ Rep Δ Es scs' s' st',
      fun _ _ => False, fun _ _ => False⟩
  | .cont l s' => ⟨fun _ => False, fun _ _ => False, fun _ _ => False,
      fun l' st' => l' = l ∧ ∃ scs', A scs' ∧ Rep Δ Es scs' s' st', fun _ _ => False⟩
  | .ret r s' => ⟨fun _ => False, fun v st' => ∃ L scs', A scs' ∧ RepL Δ L Es scs' s' st' ∧
      Ret.rel Δ.s₀ (Δ.pins.map Prod.snd) r v st',
      fun _ _ => False, fun _ _ => False, fun _ st' => Ret.thrown r ∧ ∃ L scs', A scs' ∧ RepL Δ L Es scs' s' st'⟩
  | .stuck => ⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True⟩

/-- A statement simulates its shallow model. -/
def Sim (Δ : Fn ν) (scs : List (Scope ν)) (st : Stmt) (m : SM σ ρ Unit) (scsN : List (Scope ν))
    (A : List (Scope ν) → Prop) : Prop :=
  ∀ E es s σ', Rep Δ (E :: es) scs s σ' → m s ≠ .stuck →
    Total (evalStmt · E st) (outPost Δ (E :: es) scsN A (m s)).post σ'

/-- A statement list simulates its shallow model. -/
def Sims (Δ : Fn ν) (scs : List (Scope ν)) (sts : List Stmt) (m : SM σ ρ Unit) (scsN : List (Scope ν))
    (A : List (Scope ν) → Prop) : Prop :=
  ∀ E es s σ', Rep Δ (E :: es) scs s σ' → m s ≠ .stuck →
    Total (evalStmts · E sts) (outPost Δ (E :: es) scsN A (m s)).post σ'

/-- An expression without effects has the encoding of the shallow expression's value. -/
def SimPure {α : Type} [Enc α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option α) : Prop :=
  ∀ L E es s σ' a, RepL Δ L (E :: es) scs s σ' → f s = some a →
    evalP σ' E e = some (Enc.enc a) ∧ Enc.ok a

end judgments

end JS.Shallow

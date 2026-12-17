import TS.Syntax
import JS.Logic

/-!
# Compiler correctness, as a statement

What it means for a JavaScript program to implement a program of the fragment, and the statement
that a compiler from the fragment to JavaScript is correct. Nothing here is proved.

The guarantee is one-directional. When the Lean function returns a value, the JavaScript function,
called in the semantics `JS` on arguments implementing the Lean arguments, terminates with a
result implementing that value. When the Lean function is `stuck` or does not terminate, nothing
is claimed.
-/

namespace TS

open JS (State Value)
open JS.Logic (Converges Total Extends World DenseArray run)

/-- The JavaScript value `v` implements the Lean value `x` of type `t` in the state `s`. The types
of loop states and early returns have no values at function boundaries. -/
def Implements (s : State) : (t : Ty) → t.denote → Value → Prop
  | .int, z, v => -maxSafe ≤ z ∧ z ≤ maxSafe ∧ v = .number (JS.Number.ofInt z)
  | .bool, b, v => v = .bool b
  | .unit, _, v => v = .undefined
  | .array t, xs, v =>
    ∃ l vals, v = .object l ∧ DenseArray s l vals ∧ vals.length = xs.size ∧
      ∀ i (h : i < xs.size), Implements s t xs[i] (vals.getD i .undefined)
  | .prod _ _, _, _ => False
  | .option _, _, _ => False
  | .step _, _, _ => False

/-- JavaScript values for the parameters `Γ`, last parameter first, implement Lean arguments. -/
def ArgsImplement (s : State) : (Γ : List Ty) → Env Γ → List Value → Prop
  | [], _, vs => vs = []
  | t :: Γ, ρ, v :: vs => Implements s t ρ.1 v ∧ ArgsImplement s Γ ρ.2 vs
  | _ :: _, _, [] => False

/-- The JavaScript argument of a parameter. -/
def argument : {Γ : List Ty} → Var t Γ → List Value → Value
  | _ :: _, .here, v :: _ => v
  | _ :: _, .there x, _ :: vs => argument x vs
  | _, _, _ => .undefined

/-- How a JavaScript function delivers the result of the Lean function. -/
inductive Returns : List Ty → Ty → Type where
  /-- It returns the result. -/
  | value : Returns Γ t
  /-- The result is the final content of the array passed for a parameter, which the JavaScript
  updates in place; it returns `undefined`. -/
  | update : Var (.array t) Γ → Returns Γ (.array t)
  /-- It returns the first component and updates the array of a parameter to the second. -/
  | valueAndUpdate : Var (.array u) Γ → Returns Γ (.prod t (.array u))

/-- The JavaScript result `v` and the final state deliver the Lean result `r`. -/
def Delivers (s : State) (args : List Value) : Returns Γ t → t.denote → Value → Prop
  | .value, r, v => Implements s t r v
  | .update x, r, v => v = .undefined ∧ Implements s _ r (argument x args)
  | .valueAndUpdate x, r, v => Implements s _ r.1 v ∧ Implements s _ r.2 (argument x args)

/-- The objects among the values: no two arguments may be the same array. -/
def objects (vs : List Value) : List JS.Loc :=
  vs.filterMap fun | .object l => some l | _ => none

/-- A compiled program: the JavaScript module, and for each function the name it is exported
under and how it delivers its result. -/
structure Compiled (Δ : List Sig) where
  js : JS.Program
  name : (g : Sig) → Member g Δ → String
  returns : (g : Sig) → Member g Δ → Returns g.params g.ret

/-- The functions of a program with calls nested at most `n` deep; deeper calls do not return. -/
def Program.eval (p : Program Δ) : Nat → FnEnv Δ
  | 0 => fun _ _ _ => (none : Option _)
  | n + 1 => fun g f ρ => (p g f).denote (p.eval n) ρ

/-- The module was evaluated from the initial realm, and `s` is a later state that keeps what
its evaluation left. -/
def Loaded (js : JS.Program) (s : State) : Prop :=
  ∃ s₀ v, Converges (fun k => JS.evalProgram k js) JS.initialState (.ok v, s₀) ∧ Extends s₀ s ∧ World s

/-- The value of an export of the entry module. -/
def Exported (name : String) (f : Value) (s : State) : Prop :=
  ∃ b, run (JS.resolveExport 0 name) s = (.ok (.resolved b), s) ∧ run (JS.namespaceValue b) s = (.ok f, s)

/-- The compiled program implements the program: a call of an exported function on arguments
that implement Lean arguments, no two of them the same array, terminates with what the Lean
function returns. -/
def Compiled.Correct (p : Program Δ) (c : Compiled Δ) : Prop :=
  ∀ (g : Sig) (f : Member g Δ) (s : State) (fv : Value) (ρ : Env g.params) (args : List Value)
    (n : Nat) (r : g.ret.denote),
    Loaded c.js s → Exported (c.name g f) fv s →
    ArgsImplement s g.params ρ args → (objects args).Nodup →
    p.eval n g f ρ = some (.ok r) →
    Total (fun k => JS.callFunction k fv .undefined args.reverse)
      ⟨fun v s' => Delivers s' args (c.returns g f) r v, fun _ _ => False⟩ s

/-- Compiler correctness: every program the compiler accepts, it compiles to JavaScript that
implements it. The hints `η` only choose among correct outputs, such as variable names. -/
def CompilerCorrect {Hints : Type}
    (lower : Hints → (Δ : List Sig) → Program Δ → Option (Compiled Δ)) : Prop :=
  ∀ η Δ (p : Program Δ) c, lower η Δ p = some c → c.Correct p

end TS

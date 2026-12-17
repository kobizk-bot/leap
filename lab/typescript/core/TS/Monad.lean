import Std.Tactic.Do

/-!
# The monad of imported functions

An imported TypeScript function is a Lean function in `M`. A result `ok v` says the JavaScript
returns `v`, and `thrown` that it throws. `stuck` and non-termination make no claim: the model is
`stuck` where it does not describe the JavaScript faithfully, such as an integer outside the range
JavaScript represents exactly or a read outside an array.
-/

namespace TS

inductive Err where
  /-- The model leaves the domain it describes faithfully. -/
  | stuck
  /-- The JavaScript throws an `Error` with this message. -/
  | thrown (message : String)
  deriving Repr, DecidableEq

/-- Results of imported functions: a value, an error, or `none` for non-termination. -/
abbrev M := ExceptT Err Option

def stuck : M α := throw .stuck

/-- The largest integer below which every integer is a JavaScript number, `2^53 - 1`. -/
def maxSafe : Int := 9007199254740991

/-- An integer result of JavaScript arithmetic: exact inside the safe range. -/
def chk (x : Int) : M Int := if -maxSafe ≤ x ∧ x ≤ maxSafe then pure x else stuck

/-- `xs[i]` inside the array. -/
def read (xs : Array α) (i : Int) : M α :=
  if h : 0 ≤ i ∧ i.toNat < xs.size then pure xs[i.toNat] else stuck

/-- `xs[i] = v` inside the array. -/
def write (xs : Array α) (i : Int) (v : α) : M (Array α) :=
  if h : 0 ≤ i ∧ i.toNat < xs.size then pure (xs.set i.toNat v) else stuck

/-- The largest length of a JavaScript array, `2^32 - 1`. -/
def maxLength : Nat := 4294967295

/-- `xs.push(v)`. -/
def push (xs : Array α) (v : α) : M (Array α) :=
  if xs.size < maxLength then pure (xs.push v) else stuck

/-- `xs.length`. -/
abbrev length (xs : Array α) : Int := xs.size

/-- An unbounded loop as a least fixed point: a loop that does not terminate is `none`. -/
def loop (f : Unit → β → M (ForInStep β)) (b : β) : M β := do
  match ← f () b with
  | .done b => pure b
  | .yield b => loop f b
partial_fixpoint

/-- `while` and `repeat` in `M` run `loop`, which has an unfolding equation to reason with. -/
instance : ForIn M Lean.Loop Unit := ⟨fun _ init f => loop f init⟩

end TS

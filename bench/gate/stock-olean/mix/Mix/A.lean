import Lean

/-! The import leap builds; the gate converts the other modules over it (the mixing rule). -/

@[noinline] def scale (k n : Nat) : Nat := k * n + 1

def ackA : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackA m 1
  | m + 1, n + 1 => ackA m (ackA (m + 1) n)

/-- Polymorphic and recursive: compiled as `lenA._redArg`. -/
def lenA {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => lenA xs + 1

-- Compile an alternative body for the same specialisation in the mismatch case.
elab "wrapElem" : term => do
  let stx ← if (← IO.getEnv "MIX_OTHER_BODY").isSome then `(fun x : Nat => some (x + 1)) else `(@some Nat)
  Lean.Elab.Term.elabTerm stx none

/-- Specialises `List.mapM.loop` at `some` in this module's compiled code (`List.mapM.loop._at_.wrapAll.spec_0`),
which an importer that specialises it the same way calls (the specialisation cache, `specCacheExt`). -/
def wrapAll (xs : List Nat) : Option (List Nat) := xs.mapM wrapElem

/-- The specialisation of outerMap calls the recursive specialisation of List.mapM.loop. -/
@[specialize] def outerMap (f : Nat → Option Nat) (xs : List Nat) : Option (List Nat) :=
  xs.mapM f

def nestedWrap (xs : List Nat) := outerMap wrapElem xs

/-- Its `_redArg` form keeps `a`, `k` (unboxed) and `b`, and drops `α`, the instance and `_skipped`, between kept ones. -/
@[noinline] def pick {α : Type} [Inhabited α] (a : α) (_skipped : Nat) (k : UInt8) (b : α) : α := if k = 0 then a else b

/-- In `IO`: its world parameter is `void`, which a call passes `◾`. -/
@[noinline] def report (n : Nat) : IO Unit := IO.println s!"report {n}"

/-- Uses none of its parameters: its `_redArg` form takes a single `void` one. -/
@[noinline] def emptyA {α : Type} : Array α := #[]

/-- A scalar parameter: its closure form is `bump._boxed`. -/
def bump (x : UInt8) : UInt8 := x + 1

@[specialize] def applyTwice {α : Type} (f : α → α) (x : α) : α := f (f x)

/-- Its proof is abstracted as `safe._proof_1`. -/
def safe : Fin 3 := ⟨2, by decide⟩

/-- A theorem: a declaration of no compiled code (the gate calls it through `LEAP_TEST_IR_USE`). -/
theorem scale_zero (n : Nat) : scale 0 n = 1 := by simp [scale]

/-- A definition a macro makes, of a hygienic name (`hygLen._@.Mix.A.…._hyg.N`), so an auxiliary one, polymorphic and
recursive: compiled as `hygLen._redArg._@.Mix.A.…._hyg.N`, which `COUNT`, inlined into an importer, calls, and whose
boxed form `hygLen._redArg._@.Mix.A.…._hyg.N._boxed` (`_boxed` after the macro scopes) is the closure `FN` gives. -/
macro "hyg_len " count:ident fn:ident : command => `(
  def hygLen {α : Type} : List α → Nat
    | [] => 0
    | _ :: xs => hygLen xs + 2
  @[inline] def $count (xs : List Nat) : Nat := hygLen xs
  @[inline] def $fn (_ : Unit) : List Nat → Nat := hygLen)

hyg_len hygCount hygFn

/-- An `@[extern]` definition a macro makes, of a hygienic name (`hygAdd._@.Mix.A.…._hyg.N`): its compiled code is the
attribute's, which a call of it from a module of stock's build cannot take as stock's. `FN`, inlined, calls it. -/
macro "hyg_ext " fn:ident : command => `(
  @[extern "lean_nat_add"] def hygAdd (a b : Nat) : Nat := a + b
  @[inline] def $fn (a : Nat) : Nat := hygAdd a 1)

hyg_ext hygSucc

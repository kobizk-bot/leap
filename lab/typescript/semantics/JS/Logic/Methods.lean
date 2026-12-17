import JS.Logic.World

/-!
# Method calls

Rules for the calls `a.push(x)`, `a.slice(…)` and `Math.floor(x)` that reach the realm's
built-ins: `push` and `slice` on dense arrays through `Array.prototype`, `floor` on the object
the name `Math` holds.
-/

namespace JS.Logic

open JSString (ofString)
open Builtins.Array

set_option maxRecDepth 100000 in
theorem findBuiltin_push :
    findBuiltin "Array.prototype.push" = some { name := "Array.prototype.push", call := fun _ => push } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_slice :
    findBuiltin "Array.prototype.slice" = some { name := "Array.prototype.slice", call := fun _ => slice } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_floor :
    findBuiltin "Math.floor" =
      some { name := "Math.floor", call := fun _ => Builtins.Math.exactUnary "floor" } := rfl

section methods

variable {s : State} {env : EnvLoc} {Q : Post Value}

/-- `a.push(x)` on a dense array. -/
theorem evalExpr_call_push (hw : World s) {obj argE : Expr} {l : Loc} {vals : List Value} {v : Value}
    (hobj : evalPure s env obj = some (.object l)) (hd : DenseArray s l vals)
    (harg : evalPure s env argE = some v) (hs : vals.length < 2^32 - 1)
    (hq : Q.ok (.number (.ofNat (vals.length + 1)))
      { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype (vals ++ [v])) }) :
    Total (evalExpr · env (.call (.member obj "push") [.expr argE])) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "push"))
    (name := "Array.prototype.push") hw (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, hpush, _⟩ := hw.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hpush)
  refine evalExpr_call_member hobj hf (evalArgs_pure (vs := [v]) (by simp [evalPureArgs, harg]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_push ?_⟩
  exact Total.of_forall (fun _ => run_push hw hd hs) hq

/-- `a.slice(…)` on a dense array, with safe natural arguments. -/
theorem evalExpr_call_slice (hw : World s) {obj : Expr} {args : List ArrayElem} {l : Loc}
    {vals : List Value} {vs : List Value} {a stop : Nat}
    (hobj : evalPure s env obj = some (.object l)) (hd : DenseArray s l vals)
    (hargs : evalPureArgs s env args = some vs)
    (ha0 : arg vs 0 = .number (.ofNat a)) (ha' : a ≤ 2^53)
    (hstop : (arg vs 1 = .undefined ∧ stop = vals.length) ∨
      ∃ b, arg vs 1 = .number (.ofNat b) ∧ b ≤ 2^53 ∧ stop = min b vals.length)
    (hq : Q.ok (.object s.objs.size)
      { s with objs := s.objs.push (denseArray s.intrinsics.arrayPrototype
          ((vals.drop (min a vals.length)).take (stop - min a vals.length))) }) :
    Total (evalExpr · env (.call (.member obj "slice") args)) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "slice"))
    (name := "Array.prototype.slice") hw (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, _, hslice, _⟩ := hw.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hslice)
  refine evalExpr_call_member hobj hf (evalArgs_pure hargs ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_slice ?_⟩
  exact Total.of_succ (Total.of_forall (fun _ => run_slice hw hd ha0 ha' hstop) hq)

end methods

end JS.Logic

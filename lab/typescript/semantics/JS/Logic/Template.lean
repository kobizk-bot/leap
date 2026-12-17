import JS.Logic.Frame

namespace JS.Logic

/-- Interpolate a sequence of expressions and following UTF-16 segments, from left to right. -/
def templateParts (fuel : Nat) (env : EnvLoc) (acc : JSString) : List (Expr × JSString) → M JSString
  | [] => pure acc
  | (e, text) :: rest => do
    let v ← evalExpr fuel env e
    let part ← toJSString (callFunction fuel) v
    templateParts fuel env (acc ++ part ++ text) rest

theorem templateParts_forIn (fuel : Nat) (env : EnvLoc) (parts : List (Expr × JSString))
    (acc : JSString) :
    (forIn parts acc fun (sub, text) acc => do
      let v ← evalExpr fuel env sub
      pure (.yield (acc ++ (← toJSString (callFunction fuel) v) ++ text))) =
      templateParts fuel env acc parts := by
  induction parts generalizing acc with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨e, text⟩
    simp only [List.forIn_cons, templateParts, bind_assoc, pure_bind]
    congr 1
    funext v
    congr 1
    funext part
    exact ih _

/-- A template literal starts with its first segment and interpolates the remaining segments. -/
theorem evalExpr_template {s : State} {env : EnvLoc} {Q : Post Value}
    {texts : List JSString} {subs : List Expr}
    (h : Total (fun k => templateParts k env (texts.headD default) (subs.zip texts.tail))
      ⟨fun text => Q.ok (.string text), Q.throw⟩ s) :
    Total (evalExpr · env (.template texts subs)) Q s := by
  apply Total.of_succ
  change Total (fun k => (forIn (subs.zip texts.tail) (texts.headD default) fun (sub, text) acc => do
      let v ← evalExpr k env sub
      pure (.yield (acc ++ (← toJSString (callFunction k) v) ++ text))) >>= fun acc =>
        pure (.string acc)) Q s
  simp only [templateParts_forIn]
  apply Total.bind
  exact Total.mono h (fun _ _ h => Total.pure h) (fun _ _ h => h)

theorem templateParts_nil {s : State} {env : EnvLoc} {Q : Post JSString} {acc : JSString}
    (h : Q.ok acc s) : Total (fun k => templateParts k env acc []) Q s :=
  Total.pure h

theorem templateParts_cons {s : State} {env : EnvLoc} {Q : Post JSString}
    {acc text : JSString} {e : Expr} {rest : List (Expr × JSString)}
    (h : Total (evalExpr · env e) ⟨fun v σ => ∃ part,
      (∀ k, run (toJSString (callFunction k) v) σ = (.ok part, σ)) ∧
      Total (fun k => templateParts k env (acc ++ part ++ text) rest) Q σ, Q.throw⟩ s) :
    Total (fun k => templateParts k env acc ((e, text) :: rest)) Q s := by
  change Total (fun k => evalExpr k env e >>= fun v => do
    let part ← toJSString (callFunction k) v
    templateParts k env (acc ++ part ++ text) rest) Q s
  apply Total.bind
  exact Total.mono h (fun _ _ ⟨_, hr, h⟩ => Total.bind_run hr h) (fun _ _ h => h)

end JS.Logic

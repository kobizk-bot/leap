import JS.Types.Metatheory.World
import JS.Types.Metatheory.Numbers
import JS.Run

/-!
# Safety

The safety theorems of the typing layer, stated for every amount of fuel: a typed expression,
statement or call reaches no `unsupported` case and no ill-typed state. Its value has its type,
the flow facts hold afterwards, and the store typing only grows. Exceptions and running out of
fuel are allowed: typing proves neither the absence of explicit exceptions nor termination, nor
that a binding is never read in its temporal dead zone.

The statements assume what the typing context of a well-typed program provides: the functions
created in the code assign only variables the context records as assigned by closures.

The outcome theorem does not distinguish an implicit TypeError from an explicit `throw`; proving
the absence of implicit errors needs an instrumented semantics that marks where errors arise.
-/

namespace JS.Types

/-- The variables that the functions created in code with summary `sm` assign are recorded as
assigned by closures. -/
def Ctx.Covers (Γ : Ctx) (sm : Summary) : Prop := ∀ y ∈ sm.innerAssigned, y ∈ Γ.closureWritten

/-- The outcome of evaluating an expression of type `τ` whose truthy and falsy results establish
`Φt` and `Φf`; after a `throw`, the facts `Φx` that hold anywhere in the expression. -/
def ExprOutcome (W : StoreTy) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (τ : Ty)
    (Φt Φf : Fl) (Φx : Flow) : Except Abort Value × State → Prop
  | (.ok v, s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ ValueHasType W' v (τ.subst σ) ∧
      EnvMatches W' s' env Γ σ (if toBoolean v then Φt else Φf)
  | (.error (.throw _), s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ EnvMatches W' s' env Γ σ (some Φx)
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

/-- The outcome of a statement: normal completion establishes `Φ'`, a `break` or `continue`
the facts recorded for it in `J`, a `return` gives a value of the result type. -/
def StmtOutcome (W : StoreTy) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (Φ' : Fl)
    (J : Jumps) (Φx : Flow) : Except Abort Completion × State → Prop
  | (.ok .normal, s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ EnvMatches W' s' env Γ σ Φ'
  | (.ok (.brk l), s') => ∃ W' Ψ, W ≼ W' ∧ StoreOK W' s' ∧ ((true, l), Ψ) ∈ J ∧
      EnvMatches W' s' env Γ σ (some Ψ)
  | (.ok (.cont l), s') => ∃ W' Ψ, W ≼ W' ∧ StoreOK W' s' ∧ ((false, l), Ψ) ∈ J ∧
      EnvMatches W' s' env Γ σ (some Ψ)
  | (.ok (.ret v), s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ ValueHasType W' v (Γ.ret.subst σ)
  | (.error (.throw _), s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ EnvMatches W' s' env Γ σ (some Φx)
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

/-- Typed expressions are safe, for every fuel. -/
def ExpressionSafety : Prop :=
  ∀ Γ σ Φ e τ Φt Φf W s env, HasType Γ (some Φ) e τ Φt Φf → Γ.WF → σ.map (·.1) = Γ.tvars → Closed σ →
    Γ.Covers e.summary → StoreOK W s → LibraryOK W s → EnvMatches W s env Γ σ (some Φ) →
    ∀ k, ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) ((evalExpr k env e).run s)

/-- Typed statements are safe, for every fuel. After a `throw`, the facts that hold anywhere in
the statement hold. -/
def StatementSafety : Prop :=
  ∀ Γ σ Φ L st Φ' J W s env, HasStmt Γ (some Φ) L st Φ' J → Γ.WF → σ.map (·.1) = Γ.tvars → Closed σ →
    Γ.Covers st.summary → StoreOK W s → LibraryOK W s → EnvMatches W s env Γ σ (some Φ) →
    ∀ k, StmtOutcome W env Γ σ Φ' J (Φ.weaken Γ st.summary) ((evalLabeled k env L st).run s)

/-- Every function value behaves as its type says: closures by their typing derivations,
built-ins by their contracts. -/
def CallSafety : Prop :=
  ∀ W s f F, StoreOK W s → LibraryOK W s → ValueHasType W f F → CallOK W f F

/-- The outcome of evaluating a program whose modules have local exports of the types `sigs`: a
typed state whose library is intact, in which the entry module is evaluated when its evaluation did
not throw, and every module evaluated without throwing binds its local exports to values of their
types. -/
def ProgramOutcome (p : Program) (sigs : List (List (String × Ty))) : Except Abort Value × State → Prop
  | (.ok _, s') => ∃ W, StoreOK W s' ∧ LibraryOK W s' ∧
      ((s'.modules[0]?).bind (·.evaluationError) = none → (s'.modules[0]?).map (·.status) = some .evaluated) ∧
      ∀ (i : Nat) (pm : ProgramModule) (sig : List (String × Ty)) (r : ModuleRecord), p.modules[i]? = some pm → sigs[i]? = some sig → s'.modules[i]? = some r →
        r.status = .evaluated → r.evaluationError = none →
        ∃ menv, r.environment = some menv ∧ ∀ e l t, (e, l) ∈ pm.module.exports → (e, t) ∈ sig →
          ∃ b v, BindingAt s' menv l menv b ∧ b.value = some v ∧ ValueHasType W v t
  | (.error (.throw _), _) => True
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

/-- A typed program evaluates, from the initial realm, without reaching an unmodelled case, to
exports of their types; with `CallSafety`, calls of its exports with arguments of their parameter
types are safe. -/
def ProgramSafety : Prop :=
  ∀ p D sigs, HasProgram p D sigs → ∀ k, ProgramOutcome p sigs ((evalProgram k p).run initialState)

/-! ## Basic facts -/

/-- Unreachable program points match no environment, so derivations from `dead` hold
vacuously. -/
theorem EnvMatches.not_none {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} :
    ¬ EnvMatches W s env Γ σ none := by
  simp [EnvMatches]

/-- A Number has the literal type its literal gets. -/
theorem ValueHasType.ofNumber {W : StoreTy} {n : Number} {l : Lit} (h : Lit.ofNumber? n = some l) :
    ValueHasType W (.number n) (.lit l) := by
  unfold Lit.ofNumber? at h
  by_cases hn : n.isNaN = true
  · simp [hn] at h
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    have hn' : n.isNaN = false := by simpa using hn
    by_cases hz : n.isZero = true
    · simp only [hz, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨n, rfl, Number.equal_posZero_of_isZero hz⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨n, rfl, Number.equal_refl hn'⟩

end JS.Types

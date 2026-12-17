import JS.Types.Safety.ForOf
import JS.Types.Safety.Induction

/-!
# `switch` statements

`switch (d) { case t₁: … default: … }` with literal case tests and no declarations in its
clauses: the discriminant is evaluated, the clauses run in a record of their own after the
enclosing one, from the first clause whose test strictly equals the discriminant, or else from the
default clause, falling through to the following clauses. A clause entered by its test learns
what the test says about a discriminant that is a variable or a property of one; when no test
matches, every test's failure is known.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-! ## Selecting a clause -/

/-- The value of a literal expression. -/
def litValue : Expr → Value
  | .num n => .number n
  | .str s => .string s
  | .bool b => .bool b
  | .null => .null
  | _ => .undefined

theorem run_literal {l : Expr} {u : Ty} (h : litExprTy l = some u) {k : Nat} {env : EnvLoc} {s : State} :
    run (evalExpr (k + 1) env l) s = (.ok (litValue l), s) := by
  cases l <;> simp_all [litExprTy, litValue, evalExpr, run_pure] <;> rfl

/-- Whether a clause's test strictly equals the discriminant. -/
def caseMatches (v : Value) (c : Option Expr × List Stmt) : Bool :=
  match c.1 with
  | some t => isStrictlyEqual v (litValue t)
  | none => false

/-- Selecting a clause with literal tests: the first whose test matches, without a change of
state. -/
theorem run_selectCase {env : EnvLoc} {v : Value} {s : State} :
    ∀ (cases : List (Option Expr × List Stmt)) (n : Nat),
      (∀ c ∈ cases, ∀ t, c.1 = some t → (litExprTy t).isSome = true) →
      run (selectCase n env v cases) s = (.ok (cases.findIdx? (caseMatches v)), s) ∨
        run (selectCase n env v cases) s = (.error .outOfFuel, s)
  | _, 0, _ => .inr (by simp [selectCase, run_throw])
  | [], _ + 1, _ => .inl (by simp [selectCase, run_pure])
  | (test, b) :: rest, n + 1, hl => by
    have ih := run_selectCase (env := env) (v := v) (s := s) rest n
      (fun c hc t ht => hl c (List.mem_cons_of_mem _ hc) t ht)
    cases test with
    | none =>
      simp only [selectCase, List.findIdx?_cons, caseMatches, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind]
      rcases ih with h | h <;> simp [h, run_pure]
    | some t =>
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hl (some t, b) List.mem_cons_self t rfl)
      cases n with
      | zero =>
        right
        simp [selectCase, evalExpr, run_throw]
      | succ n =>
      simp only [selectCase, List.findIdx?_cons, caseMatches]
      rw [run_bind, run_literal hu]
      dsimp only
      by_cases hm : isStrictlyEqual v (litValue t) = true
      · left; simp [hm, run_pure]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [run_bind]
        rcases ih with h | h <;> simp [h, run_pure]

/-! ## Inversions for the discriminant -/

set_option maxHeartbeats 4000000 in
/-- A variable's current type is below any type derived for it. -/
theorem HasType.ident_type_inv {Γ : Ctx} {Φ : Fl} {e : Expr} {τ : Ty} {t f : Fl}
    (hd : HasType Γ Φ e τ t f) : ∀ x Φ₀, e = .ident x → Φ = some Φ₀ →
      ∃ vt τx, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx τ = true := by
  has_type_rec (fun Γ Φ e τ _ _ _ => ∀ x Φ₀, e = .ident x → Φ = some Φ₀ →
    ∃ vt τx, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx τ = true) using hd
  case subsume =>
    intro _ _ _ _ _ _ _ _ hsub ih x Φ₀ he hΦ
    obtain ⟨vt, τx, hx, hτ, hs⟩ := ih x Φ₀ he hΦ
    exact ⟨vt, τx, hx, hτ, sub_trans _ _ _ hs hsub⟩
  case ident =>
    intro _ _ _ _ _ hx _ hτ x Φ₀ he hΦ
    cases he; cases hΦ
    exact ⟨_, _, hx, hτ, sub_refl _⟩
  all_goals intros
  all_goals first
    | trivial
    | (rename_i he _; cases he; done)
    | (rename_i _ he _; cases he; done)

set_option maxHeartbeats 4000000 in
/-- A property of a variable is read from a type of the variable's current type's supertypes
that has it. -/
theorem HasType.member_ident_inv {Γ : Ctx} {Φ : Fl} {e : Expr} {τ : Ty} {t f : Fl}
    (hd : HasType Γ Φ e τ t f) : ∀ x name Φ₀, e = .member (.ident x) name → Φ = some Φ₀ →
      ∃ vt τx sx δ, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx sx = true ∧
        memberTy sx name = some δ := by
  has_type_rec (fun Γ Φ e _ _ _ _ => ∀ x name Φ₀, e = .member (.ident x) name → Φ = some Φ₀ →
    ∃ vt τx sx δ, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx sx = true ∧
      memberTy sx name = some δ) using hd
  case subsume => intro _ _ _ _ _ _ _ _ _ ih; exact ih
  case member =>
    intro _ _ _ _ _ _ _ _ ho hm _ x name Φ₀ he hΦ
    cases he; cases hΦ
    obtain ⟨vt, τx, hx, hτ, hs⟩ := ho.ident_type_inv x _ rfl rfl
    exact ⟨vt, τx, _, _, hx, hτ, hs, hm⟩
  all_goals intros
  all_goals first
    | trivial
    | (rename_i he _; cases he; done)
    | (rename_i _ he _; cases he; done)

/-! ## What the discriminant's value says -/

/-- What evaluating a discriminant that is a variable, or a property of a variable, says about its
value: the variable's binding holds it, or holds an object from which it is read. -/
def Disc (Γ : Ctx) (s : State) (env : EnvLoc) : Expr → Value → Prop
  | .ident x, v => ∃ vt l b, Γ.lookup x = some vt ∧ BindingAt s env x l b ∧ bindingValue s l x b = some v
  | .member (.ident x) name, v => ∃ vt l b xv, Γ.lookup x = some vt ∧ BindingAt s env x l b ∧
      bindingValue s l x b = some xv ∧ ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o v
  | _, _ => True

/-- Reading a property a type has from a value of the type: a value read as a field, without a
change of state. -/
theorem member_read {W : StoreTy} {s : State} {σ : List (String × Ty)} {xv : Value} {sx δ : Ty}
    {name : String} {call : CallFn} (hs : StoreOK W s) (hv : ValueHasType W xv (sx.subst σ))
    (hm : memberTy sx name = some δ) :
    ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
      ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
  have arr : (∃ e ro, sx = .array e ro) ∨ (∃ ts ro, sx = .tuple ts ro) → name = "length" →
      ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
        ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
    intro hsx hn
    subst hn
    obtain ⟨loc, len, rfl, _, _, hfind⟩ := hv.array_length_finds hs hsx
    rw [show ofString "length" = lengthKey from rfl, run_getMember_object hs hfind, run_propertyValue_data]
    exact ⟨_, rfl, fun loc' o he ho => by cases he; exact (hfind.fieldRead ho).1 _ _ _ _ rfl⟩
  have str : (∃ str, xv = .string str) → name = "length" →
      ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
        ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
    rintro ⟨str, rfl⟩ rfl
    exact ⟨_, rfl, fun _ _ he => by cases he⟩
  have fields : sx.readField name = some δ →
      ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
        ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
    intro hrf
    obtain ⟨fv, hrun, _, hfr⟩ := record_field_value (call := call) hs hv hrf
    exact ⟨fv, hrun, hfr⟩
  cases sx with
  | array e ro =>
    simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
    exact arr (.inl ⟨e, ro, rfl⟩) hm.1
  | tuple ts ro =>
    simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
    exact arr (.inr ⟨ts, ro, rfl⟩) hm.1
  | string =>
    simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
    exact str (by rw [Ty.subst_string] at hv; exact hv) hm.1
  | lit l =>
    cases l with
    | str x =>
      simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
      exact str (by rw [Ty.subst_lit] at hv; exact ⟨_, hv⟩) hm.1
    | _ => exact fields (by simpa [memberTy] using hm)
  | intrinsic n c =>
    obtain ⟨⟨b, τ'⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [Ty.subst_intrinsic] at hv
    obtain ⟨l, o, fv, rfl, ho, hrun, hfr, _⟩ := hv.intrinsic_member (call := call) hs hl
    exact ⟨fv, hrun, fun loc o' he ho' => by
      cases he; rw [ho] at ho'; cases ho'; exact hfr⟩
  | _ => exact fields (by simpa [memberTy] using hm)

/-- A discriminant evaluates as `Disc` says. -/
theorem disc_eval {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s s' : State}
    {env : EnvLoc} {d : Expr} {δ : Ty} {t f : Fl} {v : Value} (ht : Typed W s env Γ σ Φ)
    (hd : HasType Γ (some Φ) d δ t f) (hr : run (evalExpr k env d) s = (.ok v, s')) : Disc Γ s' env d v := by
  have binding : ∀ {x vt}, Γ.lookup x = some vt → ∀ {β : Type} {g : Value → M β} {a : β} {s'' : State},
      run (getBinding env x >>= g) s = (.ok a, s'') →
      ∃ l b xv, BindingAt s env x l b ∧ bindingValue s l x b = some xv ∧ run (getBinding env x >>= g) s = run (g xv) s := by
    intro x vt hx β g a s'' hrun
    obtain ⟨l, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
    cases hv : bindingValue s l x b with
    | none =>
      rw [run_bind, run_getBinding_none ht.store hb hbs hv, run_throwError] at hrun
      cases hrun
    | some xv =>
      exact ⟨l, b, xv, hb, hv, by rw [run_bind, run_getBinding_some ht.store hb hv]⟩
  cases d with
  | ident x =>
    obtain ⟨vt, τx, hx, _, _⟩ := hd.ident_type_inv x Φ rfl rfl
    cases k with
    | zero => simp [evalExpr, run_throw] at hr
    | succ k =>
    rw [evalExpr_ident] at hr
    have hr' : run (getBinding env x >>= pure) s = (.ok v, s') := by simpa using hr
    obtain ⟨l, b, xv, hb, hv, heq⟩ := binding hx hr'
    rw [heq, run_pure] at hr'
    cases hr'
    exact ⟨vt, l, b, hx, hb, hv⟩
  | member o name =>
    cases o with
    | ident x =>
      obtain ⟨vt, τx, sx, δ', hx, hτ, hsub, hm⟩ := hd.member_ident_inv x name Φ rfl rfl
      cases k with
      | zero => simp [evalExpr, run_throw] at hr
      | succ k =>
      cases k with
      | zero => simp [evalExpr, run_throw] at hr
      | succ k =>
      rw [evalExpr_member, evalExpr_ident] at hr
      obtain ⟨l, b, xv, hb, hv, heq⟩ := binding hx hr
      rw [heq] at hr
      have hxv := ((show EnvMatches W s env Γ σ (some Φ) from ht.flow).current_value hx hτ hb hv).of_subtype
        (sub_subst σ _ _ hsub)
      obtain ⟨fv, hrun, hfr⟩ := member_read (call := callFunction (k + 1)) ht.store hxv hm
      rw [hrun] at hr
      cases hr
      exact ⟨vt, l, b, xv, hx, hb, hv, hfr⟩
    | _ => trivial
  | _ => trivial

/-! ## Narrowing by the tests -/

/-- A literal test's outcome holds of the discriminant. -/
theorem caseFlow_sound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ : Flow} {d t : Expr} {v : Value} {u : Ty} {eq : Bool} (hs : StoreOK W s)
    (hf : EnvMatches W s env Γ σ (some Φ)) (hdisc : Disc Γ s env d v) (hl : litExprTy t = some u)
    (heq : isStrictlyEqual v (litValue t) = eq) : EnvMatches W s env Γ σ (caseFlow Γ Φ d u eq) := by
  obtain ⟨w, w', hw, hw', he⟩ := lit_eval hl
  have hwv : w = litValue t := by
    have h1 := hw 0 env s
    rw [run_literal hl] at h1
    cases h1; rfl
  subst hwv
  have htest : isStrictlyEqual v w' = eq := by rw [← he]; exact heq
  cases d with
  | ident x =>
    obtain ⟨vt, l, b, hx, hb, hv⟩ := hdisc
    simp only [caseFlow]
    split
    · exact hf.narrowEq hx (by assumption) hb hv hw' htest
    · exact hf
  | member o name =>
    cases o with
    | ident x =>
      obtain ⟨vt, l, b, xv, hx, hb, hv, hfr⟩ := hdisc
      simp only [caseFlow]
      split
      · exact hf.narrowField_test hs hx (by assumption) hb hv hw' hfr htest
      · exact hf
    | _ => exact hf
  | _ => exact hf

theorem clauseFlow_sound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ : Flow} {d : Expr} {v : Value} {test : Option Expr} (hs : StoreOK W s)
    (hf : EnvMatches W s env Γ σ (some Φ)) (hdisc : Disc Γ s env d v)
    (hm : ∀ t, test = some t → isStrictlyEqual v (litValue t) = true) :
    EnvMatches W s env Γ σ (clauseFlow Γ Φ d test) := by
  cases test with
  | none => exact hf
  | some t =>
    simp only [clauseFlow]
    split
    · exact caseFlow_sound hs hf hdisc (by assumption) (hm t rfl)
    · exact hf

/-- When no test matches, every test's failure holds of the discriminant. -/
theorem noMatchFlow_sound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {d : Expr} {v : Value} (hs : StoreOK W s) (hdisc : Disc Γ s env d v) :
    ∀ (tests : List (Option Expr)) (Φ : Flow), EnvMatches W s env Γ σ (some Φ) →
      (∀ t, some t ∈ tests → isStrictlyEqual v (litValue t) = false) →
      EnvMatches W s env Γ σ (noMatchFlow Γ Φ d tests)
  | [], _, hf, _ => hf
  | none :: ts, Φ, hf, hts => by
    simp only [noMatchFlow]
    exact noMatchFlow_sound hs hdisc ts Φ hf (fun t ht => hts t (List.mem_cons_of_mem _ ht))
  | some t :: ts, Φ, hf, hts => by
    simp only [noMatchFlow]
    split
    · rename_i u hu
      have hc := caseFlow_sound hs hf hdisc hu (hts t List.mem_cons_self)
      obtain ⟨Φ', hΦ', hf'⟩ := hc.some_of
      rw [hΦ', Option.bind_some]
      exact noMatchFlow_sound hs hdisc ts Φ' hf' (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    · exact noMatchFlow_sound hs hdisc ts Φ hf (fun t ht => hts t (List.mem_cons_of_mem _ ht))

/-! ## Running the clauses -/

/-- Statements of the fragment that are not declarations. -/
def NoDecl (ss : List Stmt) : Prop := ∀ st ∈ ss, st.inFragment = true ∧ ∀ k ds, st ≠ .decl k ds

theorem HasCases.drop {Γ : Ctx} {Φd : Flow} {d : Expr} :
    ∀ {fall : Fl} {cases : List (Option Expr × List Stmt)} {Φ' : Fl} {J : Jumps},
      HasCases Γ Φd d fall cases Φ' J → ∀ i, ∃ fall' J', HasCases Γ Φd d fall' (cases.drop i) Φ' J' ∧ ∀ j ∈ J', j ∈ J
  | _, _, _, _, h, 0 => ⟨_, _, h, fun _ h => h⟩
  | _, [], _, _, h, _ + 1 => ⟨_, _, h, fun _ h => h⟩
  | _, _ :: _, _, _, h, i + 1 => by
    cases h with
    | cons _ hrest =>
      obtain ⟨fall', J', h', hJ⟩ := hrest.drop i
      exact ⟨fall', J', h', fun j hj => List.mem_append_right _ (hJ j hj)⟩

/-- The statements of a clause, then the following clauses, falling through: safe with each fuel
up to `k + 1`. -/
theorem safe_caseStmts {k : Nat} (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx}
    {σ : List (String × Ty)} {env : EnvLoc} {Φd : Flow} {d : Expr} :
    ∀ (n : Nat), n ≤ k + 1 → ∀ (cs : List (Option Expr × List Stmt)) (ss : List Stmt) {Ψ : Flow}
      {Φs Φ' : Fl} {J₁ J₂ : Jumps} {W : StoreTy} {s : State},
      NoDecl (ss ++ cs.flatMap (·.2)) → HasStmts Γ (some Ψ) ss Φs J₁ → HasCases Γ Φd d Φs cs Φ' J₂ →
      Γ.Covers (Stmt.summaries (ss ++ cs.flatMap (·.2))) → Typed W s env Γ σ Ψ →
      Out W s env (Stmt.summaries (ss ++ cs.flatMap (·.2))) [] (StmtR env Γ σ Φ' (J₁ ++ J₂))
        (run (evalStmts n env (ss ++ cs.flatMap (·.2))) s) := by
  intro n
  induction n with
  | zero => intros; simp only [evalStmts, run_throw]; trivial
  | succ n ih =>
  intro hn
  have consCase : ∀ (cs : List (Option Expr × List Stmt)) (st : Stmt) (ss : List Stmt) {Ψ : Flow}
      {Φs Φ' : Fl} {J₁ J₂ : Jumps} {W : StoreTy} {s : State},
      NoDecl (st :: ss ++ cs.flatMap (·.2)) → HasStmts Γ (some Ψ) (st :: ss) Φs J₁ →
      HasCases Γ Φd d Φs cs Φ' J₂ → Γ.Covers (Stmt.summaries (st :: ss ++ cs.flatMap (·.2))) →
      Typed W s env Γ σ Ψ →
      Out W s env (Stmt.summaries (st :: ss ++ cs.flatMap (·.2))) [] (StmtR env Γ σ Φ' (J₁ ++ J₂))
        (run (evalStmts (n + 1) env (st :: ss ++ cs.flatMap (·.2))) s) := by
    intro cs st ss Ψ Φs Φ' J₁ J₂ W s hnd hss hcs hc ht
    have hst := hnd st List.mem_cons_self
    cases hss with
    | decl _ _ _ => exact absurd rfl (hst.2 _ _)
    | cons hd₁ hrest =>
      rename_i Φ₁ Jst Jss
      rw [List.cons_append, summaries_cons] at hc ⊢
      rw [evalStmts_cons]
      have ho : Out W s env st.summary [] (StmtR env Γ σ Φ₁ Jst) (run (evalStmt n env st) s) := by
        cases n with
        | zero => simp only [evalStmt, run_throw]; trivial
        | succ m => rw [evalStmt_succ]; exact ihs m (by omega) hst.1 hd₁ hc.left ht
      refine Out.bind ht.store ht.env ho fun W₁ c s₁ hst₁ hR => ?_
      cases c with
      | normal =>
        obtain ⟨Φ₂, heq, hf⟩ := (show EnvMatches W₁ s₁ env Γ σ Φ₁ from hR).some_of
        rw [heq] at hrest
        exact (ih (by omega) cs ss (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) hrest hcs hc.right
          (ht.next hst₁ hf)).mono (fun _ h => h) (fun h => h) (fun _ h => h)
          (fun _ _ _ _ hR' => hR'.mono (fun h => h)
            (fun j Ψ hm hf => ⟨Ψ, by rw [List.append_assoc]; exact List.mem_append_right _ hm, hf⟩) rfl)
      | brk l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        exact Out.pure hst₁.ok ⟨Ψ, List.mem_append_left _ (List.mem_append_left _ hm), hf⟩
      | cont l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        exact Out.pure hst₁.ok ⟨Ψ, List.mem_append_left _ (List.mem_append_left _ hm), hf⟩
      | ret v => exact Out.pure hst₁.ok hR
  intro cs
  induction cs with
  | nil =>
    intro ss Ψ Φs Φ' J₁ J₂ W s hnd hss hcs hc ht
    cases ss with
    | nil =>
      cases hss
      cases hcs
      simp only [List.flatMap_nil, List.append_nil, evalStmts]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Ψ) from ht.flow)
    | cons st ss => exact consCase [] st ss hnd hss hcs hc ht
  | cons c cs ihc =>
    intro ss Ψ Φs Φ' J₁ J₂ W s hnd hss hcs hc ht
    cases ss with
    | cons st ss => exact consCase (c :: cs) st ss hnd hss hcs hc ht
    | nil =>
      cases hss
      cases hcs with
      | cons hbody hrest =>
      obtain ⟨Ψ', heq, hf⟩ := (EnvMatches.join_right _ (show EnvMatches W s env Γ σ (some Ψ) from ht.flow)
        ht.store).some_of
      rw [heq] at hbody
      have := ihc _ (by simpa [List.flatMap_cons] using hnd) hbody hrest (by simpa [List.flatMap_cons] using hc)
        (ht.next (Step.refl ht.store env {} []) hf)
      simpa [List.flatMap_cons] using this

/-! ## The statement -/

theorem Out.map {α β : Type} {W : StoreTy} {s s₀ : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    {R : StoreTy → α → State → Prop} {R' : StoreTy → β → State → Prop} {f : α → β} {x : M α}
    (h : Out W s env sm inits R (run x s₀)) (hf : ∀ W' a s', R W' a s' → R' W' (f a) s') :
    Out W s env sm inits R' (run (f <$> x) s₀) := by
  rw [Logic.run_map]
  generalize run x s₀ = o at h ⊢
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v => exact h
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hR⟩ := h
    exact ⟨W', hst, hf _ _ _ hR⟩

theorem lexicalNames_noDecl : ∀ {ss : List Stmt}, NoDecl ss → lexicalNames ss = []
  | [], _ => rfl
  | st :: ss, h => by
    rw [lexicalNames_cons, lexicalNames_single_nil (h st List.mem_cons_self).1 (h st List.mem_cons_self).2,
      lexicalNames_noDecl (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem functionDecls_of_scopeNames : ∀ {ss : List Stmt}, scopeNames ss = [] → functionDecls ss = []
  | [], _ => rfl
  | st :: ss, h => by
    have h' : scopeNames ss = [] := by
      cases st <;> simp_all [scopeNames]
      all_goals (rename_i k _; cases k <;> simp_all)
    have := functionDecls_of_scopeNames h'
    cases st <;> simp_all [scopeNames, functionDecls]

/-- One summary's facts are among another's. -/
def SubSummary (a b : Summary) : Prop :=
  (∀ x ∈ a.assigned, x ∈ b.assigned) ∧ (a.calls = true → b.calls = true) ∧
    (∀ x ∈ a.innerAssigned, x ∈ b.innerAssigned)

theorem SubSummary.append {a b c : Summary} (ha : SubSummary a c) (hb : SubSummary b c) : SubSummary (a ++ b) c :=
  ⟨fun x hx => by simp only [Summary.append_assigned, List.mem_append] at hx; rcases hx with h | h
                  · exact ha.1 x h
                  · exact hb.1 x h,
   fun h => by simp only [Summary.append_calls, Bool.or_eq_true] at h; rcases h with h | h
               · exact ha.2.1 h
               · exact hb.2.1 h,
   fun x hx => by simp only [Summary.append_innerAssigned, List.mem_append] at hx; rcases hx with h | h
                  · exact ha.2.2 x h
                  · exact hb.2.2 x h⟩

theorem SubSummary.left (a b : Summary) : SubSummary a (a ++ b) :=
  ⟨fun x h => by simp [h], fun h => by simp [h], fun x h => by simp [h]⟩

theorem SubSummary.right (a b : Summary) : SubSummary b (a ++ b) :=
  ⟨fun x h => by simp [h], fun h => by simp [h], fun x h => by simp [h]⟩

theorem SubSummary.trans {a b c : Summary} (h₁ : SubSummary a b) (h₂ : SubSummary b c) : SubSummary a c :=
  ⟨fun x h => h₂.1 x (h₁.1 x h), fun h => h₂.2.1 (h₁.2.1 h), fun x h => h₂.2.2 x (h₁.2.2 x h)⟩

theorem SubSummary.empty (b : Summary) : SubSummary {} b :=
  ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩

theorem summaries_append_sub : ∀ (a b : List Stmt),
    SubSummary (Stmt.summaries (a ++ b)) (Stmt.summaries a ++ Stmt.summaries b)
  | [], b => by
    simp only [List.nil_append]
    exact SubSummary.right _ _
  | st :: a, b => by
    rw [List.cons_append, summaries_cons, summaries_cons]
    exact (SubSummary.left _ _).trans (SubSummary.left _ (Stmt.summaries b)) |>.append
      ((summaries_append_sub a b).trans ((SubSummary.right st.summary _).trans (SubSummary.left _ _) |>.append
        (SubSummary.right _ _)))

/-- The statements from a clause on are among the clauses' summaries. -/
theorem caseSummaries_drop : ∀ (cases : List (Option Expr × List Stmt)) (i : Nat),
    SubSummary (Stmt.summaries ((cases.drop i).flatMap (·.2))) (Stmt.caseSummaries cases)
  | [], _ => by simpa [Stmt.summaries] using SubSummary.empty _
  | (t, ss) :: cs, 0 => by
    simp only [List.drop_zero, List.flatMap_cons, Stmt.caseSummaries]
    refine (summaries_append_sub ss _).trans (SubSummary.append ?_ ?_)
    · exact (SubSummary.right (Expr.optSummary t) _).trans (SubSummary.left _ _)
    · exact (by simpa using caseSummaries_drop cs 0 : SubSummary _ _).trans (SubSummary.right _ _)
  | (t, ss) :: cs, i + 1 => by
    simp only [List.drop_succ_cons, Stmt.caseSummaries]
    exact (caseSummaries_drop cs i).trans (SubSummary.right _ _)

theorem evalLabeled_switch {k : Nat} {env : EnvLoc} {L : List String} {d : Expr}
    {cases : List (Option Expr × List Stmt)} :
    evalLabeled (k + 1) env L (.switch d cases) = (do
      let v ← evalExpr k env d
      let benv ← allocEnv { outer := some env }
      instantiateLexical benv (cases.flatMap fun c => c.2)
      exitBreakable <$> evalSwitch k benv v cases) := by
  rfl

theorem noDecl_cases : ∀ {cases : List (Option Expr × List Stmt)}, Stmt.casesInFragment cases = true →
    NoDecl (cases.flatMap (·.2))
  | [], _ => fun _ h => by cases h
  | (_, body) :: cases, h => by
    simp only [Stmt.casesInFragment, Bool.and_eq_true] at h
    intro st hst
    rw [List.flatMap_cons, List.mem_append] at hst
    rcases hst with hst | hst
    · refine ⟨listInFragment_mem h.1.1.2 st hst, fun k ds he => ?_⟩
      subst he
      have := List.all_eq_true.mp h.1.2 _ hst
      simp at this
    · exact noDecl_cases h.2 st hst

/-- `switch` statements of the fragment are safe with fuel `k + 1`. -/
theorem safe_switchStmt {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    {L : List String} {d : Expr} {cases : List (Option Expr × List Stmt)} {Φ' : Fl} {J : Jumps}
    {W : StoreTy} {s : State} {env : EnvLoc} (hfd : FragmentExpr d) (hnd : NoDecl (cases.flatMap (·.2)))
    (hd : HasStmt Γ (some Φ) L (.switch d cases) Φ' J) (hc : Γ.Covers (Stmt.switch d cases).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.switch d cases).summary [] (StmtR env Γ σ Φ' J)
      (run (evalLabeled (k + 1) env L (.switch d cases)) s) := by
  cases hd with
  | switch hdd hval hlit hscope _hnd _ hcases =>
  rename_i δ t f Φd Φend J₀ _
  have hS : (Stmt.switch d cases).summary = d.summary ++ Stmt.caseSummaries cases := by simp only [Stmt.summary]
  have hdS : SubSummary d.summary (Stmt.switch d cases).summary := hS ▸ SubSummary.left _ _
  have hcS : SubSummary (Stmt.caseSummaries cases) (Stmt.switch d cases).summary := hS ▸ SubSummary.right _ _
  have hcd : Γ.Covers d.summary := fun y hy => hc y (hdS.2.2 y hy)
  have hlexn := lexicalNames_noDecl hnd
  have hfdn := functionDecls_of_scopeNames hscope
  have hlitAll : ∀ c ∈ cases, ∀ t, c.1 = some t → (litExprTy t).isSome = true := by
    intro c hc' t' ht'
    have := List.all_eq_true.mp hlit c hc'
    rw [ht'] at this
    simpa using this
  rw [evalLabeled_switch, run_bind]
  have hout := ihe k (Nat.le_refl k) hfd hdd hcd ht
  generalize hr : run (evalExpr k env d) s = r at hout ⊢
  rcases r with ⟨res, s₁⟩
  cases res with
  | error e =>
    dsimp only
    cases e with
    | throw v' =>
      obtain ⟨W', hst, hv⟩ := hout
      exact ⟨W', hst.mono hdS.1 hdS.2.1 (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact hout
  | ok v =>
  dsimp only
  obtain ⟨W₁, hst₁, _, _, hfv⟩ := hout
  have hdisc := disc_eval ht hdd hr
  have hs₁ := hst₁.ok
  have hfΦd : FlowOK W₁ s₁ env Γ σ Φd := by
    have := hfv.val hs₁
    rw [hval] at this
    exact this
  have henv₁ : ∃ e, s₁.env? env = some e := by
    obtain ⟨e, he⟩ := ht.env
    obtain ⟨e', he', _⟩ := hst₁.preserves.envs env e he
    exact ⟨e', he'⟩
  -- the record of the clauses
  let rb : EnvRec := { outer := some env }
  obtain ⟨e₁, he₁⟩ := henv₁
  have hwfb : Logic.EnvWF s₁ s₁.envs.size rb :=
    ⟨fun o ho => by cases ho; exact Logic.lt_of_env? he₁, fun _ h => by simp [rb] at h, fun _ h => by cases h⟩
  have hokb : StoreOK (W₁.withEnv s₁.envs.size [] []) (s₁.pushEnv rb) :=
    hs₁.pushEnv (by simp) (fun _ _ h => by cases h) hwfb rfl
  have henb : Step W₁ s₁ (W₁.withEnv s₁.envs.size [] []) (s₁.pushEnv rb) env {} [] :=
    Step.call_entry hs₁ (Grows.refl s₁) rfl (fun l o c ho hk => ⟨o, ho, hk⟩) hokb
  have enter : ∀ {Ψ : Flow}, FlowOK W₁ s₁ env (Γ.pushJump .switch) σ Ψ →
      FlowOK (W₁.withEnv s₁.envs.size [] []) (s₁.pushEnv rb) s₁.envs.size (Γ.pushJump .switch) σ Ψ := by
    intro Ψ h
    have h₂ := FlowOK.pushEnv (r := rb) (bs := []) (sh := []) hs₁ h
    obtain ⟨tv, htv, htt⟩ := h.this
    have := FlowOK.enter_rec (env := env) (Φ := Ψ) (Ψ := Ψ) (decls := []) (by simp [Ctx.fresh]) h₂.vars
      h₂.scope h₂.types h₂.bounds pushEnv_env?_new rfl rfl rfl (fun x _ _ => rfl) (fun x vt h => by cases h)
      (by simp [StoreTy.withEnv, blockTy]) (by simp [StoreTy.withEnv, blockShared]) rfl rfl
      ⟨tv, .outer pushEnv_env?_new rfl rfl ((Preserves.pushEnv (W := W₁)).this htv),
        ValueHasType.mono (hs₁.withEnv_ext [] []) _ htt⟩
    rwa [Ctx.extend_nil] at this
  rw [run_bind, Logic.run_allocEnv]
  dsimp only
  rw [run_bind, show run (instantiateLexical s₁.envs.size (cases.flatMap fun c => c.2)) (s₁.pushEnv rb) =
    (.ok (), s₁.pushEnv rb) by simp [instantiateLexical, hlexn, hfdn, run_pure]]
  dsimp only
  -- leaving the record of the clauses
  have exitR : ∀ {W' : StoreTy} {s' : State} {sm sm' : Summary} {inits : List String} {Ψ : Flow},
      Step (W₁.withEnv s₁.envs.size [] []) (s₁.pushEnv rb) W' s' s₁.envs.size sm inits →
      Step W₁ s₁ W' s' env sm' [] → FlowOK W' s' s₁.envs.size (Γ.pushJump .switch) σ Ψ →
      FlowOK W' s' env Γ σ Ψ := by
    intro W' s' sm sm' inits Ψ hin hst h
    obtain ⟨rn, hrn, ho, hth, _, hmut, _⟩ := hin.preserves.envs _ rb pushEnv_env?_new
    have hnames : ∀ x, (Γ.lookup x).isSome = true → rn.vars.lookup x = none := by
      intro x _
      have := hmut x
      simp only [rb, List.lookup_nil, Option.map_none] at this
      cases h' : rn.vars.lookup x with
      | none => rfl
      | some _ => rw [h'] at this; cases this
    have hx := FlowOK.exit (decls := []) hrn ho hth hnames (by simp [Ctx.fresh])
      (by rw [Ctx.extend_nil]; exact h.popJump) hfΦd hs₁ hst.preserves hst.ext hst.newEnvs
    exact hx.congr (by simp [Flow.drop, Flow.forget]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm)
      (by simp [Flow.drop, Flow.forget]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm)
  -- running from a clause the discriminant's value selects
  have fromClause : ∀ (n i : Nat) (hi : i < cases.length), n ≤ k →
      (∀ t, (cases[i]'hi).1 = some t → isStrictlyEqual v (litValue t) = true) →
      Out W₁ s₁ env (Stmt.switch d cases).summary []
        (fun W' c s' => StmtR env Γ σ (Fl.join Φend (Fl.join (bif cases.any (·.1.isNone) then none
          else noMatchFlow Γ Φd d (cases.map (·.1))) (J₀.flow isBreak))) (J₀.rest isBreak) W' (exitBreakable c) s')
        (run (evalStmts n s₁.envs.size ((cases.drop i).flatMap (·.2))) (s₁.pushEnv rb)) := by
    intro n i hi hn hmt
    obtain ⟨fall', J', hcs', hJ'⟩ := hcases.drop i
    have hdrop := List.drop_eq_getElem_cons hi
    generalize cases[i]'hi = ci at hdrop hmt
    obtain ⟨test, body⟩ := ci
    rw [hdrop] at hcs'
    cases hcs' with
    | cons hbody hrest =>
    rename_i Φs J₁ J₂
    have hentry : EnvMatches W₁ s₁ env (Γ.pushJump .switch) σ
        (clauseFlow (Γ.pushJump .switch) Φd d test) :=
      clauseFlow_sound hs₁ (show EnvMatches W₁ s₁ env (Γ.pushJump .switch) σ (some Φd) from hfΦd.pushJump)
        hdisc hmt
    obtain ⟨Ψ, hΨ, hfΨ⟩ := (hentry.join_left fall' hs₁).some_of
    rw [hΨ] at hbody
    have htb : Typed (W₁.withEnv s₁.envs.size [] []) (s₁.pushEnv rb) s₁.envs.size (Γ.pushJump .switch) σ Ψ :=
      ⟨ht.tvars, hokb, (ht.library.step hst₁).step henb, enter hfΨ, ht.closed,
        henb.closures (hst₁.closures ht.closures), ht.wf⟩
    have hsub : ∀ st ∈ (cases.drop i).flatMap (·.2), st ∈ cases.flatMap (·.2) := by
      intro st hst
      obtain ⟨c, hc', hst'⟩ := List.mem_flatMap.mp hst
      exact List.mem_flatMap.mpr ⟨c, List.mem_of_mem_drop hc', hst'⟩
    have hsum := caseSummaries_drop cases i
    rw [hdrop] at hsub hsum ⊢
    simp only [List.flatMap_cons] at hsub hsum ⊢
    have h := safe_caseStmts (Γ := Γ.pushJump .switch) (Φd := Φd) (d := d) ihs n (by omega) (cases.drop (i + 1))
      body (fun st hst => hnd st (hsub st hst)) hbody hrest
      (fun y hy => hc y (hcS.2.2 y (hsum.2.2 y hy))) htb
    refine (Out.scope hs₁ ⟨e₁, he₁⟩ henb pushEnv_env?_new rfl (Step.refl hokb _ {} []) h).mono
      (fun x hx => hcS.1 x (hsum.1 x (by simpa using hx))) (fun h => hcS.2.1 (hsum.2.1 (by simpa using h)))
      (fun _ h => h) (fun W' c s' hst ⟨hin, _, hR⟩ => ?_)
    have hJ : ∀ j Ψ', (j, Ψ') ∈ J₁ ++ J₂ → (j, Ψ') ∈ J₀ := fun j Ψ' hm => hJ' _ hm
    cases c with
    | normal =>
      obtain ⟨Ψe, he, hfe⟩ := (show EnvMatches W' s' s₁.envs.size (Γ.pushJump .switch) σ Φend from hR).some_of
      rw [he]
      exact EnvMatches.join_left _ (show EnvMatches W' s' env Γ σ (some Ψe) from exitR hin hst hfe) hst.ok
    | brk l =>
      obtain ⟨Ψb, hm, hfb⟩ := hR
      cases l with
      | none =>
        exact EnvMatches.join_right _ (EnvMatches.join_right _
          (Jumps.flow_mem (p := isBreak) hst.ok (hJ _ _ hm) rfl (exitR hin hst hfb)) hst.ok) hst.ok
      | some l => exact ⟨Ψb, List.mem_filter.mpr ⟨hJ _ _ hm, by simp [isBreak]⟩, exitR hin hst hfb⟩
    | cont l =>
      obtain ⟨Ψb, hm, hfb⟩ := hR
      exact ⟨Ψb, List.mem_filter.mpr ⟨hJ _ _ hm, by simp [isBreak]⟩, exitR hin hst hfb⟩
    | ret r => exact hR
  have selected : ∀ {p : Option Expr × List Stmt → Bool} {i : Nat}, cases.findIdx? p = some i →
      ∃ hi : i < cases.length, p (cases[i]'hi) = true := by
    intro p i h
    obtain ⟨hi, hfi⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp h
    subst hfi
    exact ⟨hi, List.findIdx_getElem⟩
  cases k with
  | zero =>
    rw [Logic.run_map]
    simp only [evalSwitch, run_throw]
    trivial
  | succ k =>
  simp only [evalSwitch]
  refine (Out.of_step ht.store ht.env hst₁ (Out.map (s₀ := s₁.pushEnv rb) (f := exitBreakable)
    (R := fun W' c s' => StmtR env Γ σ (Fl.join Φend (Fl.join (bif cases.any (·.1.isNone) then none
      else noMatchFlow Γ Φd d (cases.map (·.1))) (J₀.flow isBreak))) (J₀.rest isBreak) W' (exitBreakable c) s')
    ?_ (fun W' c s' h => h))).mono
    (fun x hx => by
      rw [Summary.append_assigned, List.mem_append] at hx
      rcases hx with h | h
      · exact hdS.1 x h
      · exact h)
    (fun h => by
      rw [Summary.append_calls, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hdS.2.1 h
      · exact h) (fun _ h => h) (fun _ _ _ _ h => h)
  rw [run_bind]
  rcases run_selectCase (env := s₁.envs.size) (v := v) (s := s₁.pushEnv rb) cases k hlitAll with hsel | hsel
  rotate_left
  · rw [hsel]; trivial
  rw [hsel]
  dsimp only
  rcases hm : List.findIdx? (caseMatches v) cases with _ | i
  · dsimp only
    split
    · -- no clause matches and there is no default clause
      rename_i hdf
      rw [run_pure]
      have hany : cases.any (·.1.isNone) = false := by
        rw [List.any_eq_false]
        intro c hc'
        have := List.findIdx?_eq_none_iff.mp hdf c hc'
        simp [this]
      have hall : ∀ t, some t ∈ cases.map (·.1) → isStrictlyEqual v (litValue t) = false := by
        intro t ht'
        obtain ⟨c, hc', hct⟩ := List.mem_map.mp ht'
        have := List.findIdx?_eq_none_iff.mp hm c hc'
        simpa [caseMatches, hct] using this
      obtain ⟨Ψn, hΨn, hfn⟩ := (noMatchFlow_sound hs₁ hdisc (cases.map (·.1)) Φd hfΦd hall).some_of
      have hfn' := FlowOK.pushEnv (r := rb) (bs := []) (sh := []) hs₁ hfn
      refine ⟨_, henb.mono (fun _ h => by cases h) (fun h => by cases h) (fun _ h => h), ?_⟩
      show EnvMatches _ _ env Γ σ _
      rw [hany]
      simp only [Bool.cond_false]
      rw [hΨn]
      exact EnvMatches.join_right _ (EnvMatches.join_left _ (show EnvMatches _ _ env Γ σ (some Ψn) from hfn')
        hokb) hokb
    · -- the default clause
      rename_i i hdf
      obtain ⟨hi, hdef⟩ := selected hdf
      exact fromClause k i hi (by omega) (fun t ht' => by simp [ht'] at hdef)
  · -- the first clause whose test matches
    dsimp only
    obtain ⟨hi, hmt⟩ := selected hm
    exact fromClause k i hi (by omega) (fun t ht' => by simpa [caseMatches, ht'] using hmt)

end JS.Types

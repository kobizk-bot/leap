import JS.Types.Safety.Spread
import JS.Types.Safety.PlaceAssign
import JS.Types.Safety.CompoundAssign
import JS.Types.Safety.ObjectLit
import JS.Types.Safety.NamedFunction
import JS.Types.Safety.AssignPattern
import JS.Types.Safety.Template
import JS.Types.Safety.CallArgs
import JS.Types.Safety.IsArray
import JS.Types.Safety.Callback
import JS.Types.Safety.Construct

/-!
# Expressions of the fragment

Literals, template literals, variables, `this`, the operators and tests, conditionals and logical
operators, property and index reads, assignments and updates of variables, properties and
elements, destructuring assignments, function literals, calls of values and methods with
expression and spread arguments, `Array.isArray` tests, construction of errors, array literals, and object literals of initialized properties
and methods.
The safety of an expression at one more fuel follows from that of expressions with each fuel up
to it and from that of calls with as much fuel.
-/


namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem Expr.listInFragment_mem {es : List Expr} (h : Expr.listInFragment es = true) :
    ∀ e ∈ es, FragmentExpr e := by
  induction es with
  | nil => intro e he; cases he
  | cons a es ih =>
    intro e he
    simp only [Expr.listInFragment, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact ih h.2 e he

theorem ArrayElem.elemsInFragment_mem {elems : List ArrayElem} (h : ArrayElem.elemsInFragment elems = true) :
    ∀ el ∈ elems, ∃ e, (el = .expr e ∨ el = .spread e) ∧ FragmentExpr e := by
  induction elems with
  | nil => intro el hel; cases hel
  | cons a elems ih =>
    intro el hel
    cases a with
    | expr e | spread e =>
      simp only [ArrayElem.elemsInFragment, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hel with rfl | hel
      · exact ⟨e, by simp, h.1⟩
      · exact ih h.2 el hel
    | hole => simp [ArrayElem.elemsInFragment] at h

/-- The elements of a tuple literal are expressions. -/
theorem HasTupleElems.exprs {Γ : Ctx} :
    ∀ {Φ Φ' : Fl} {elems : List ArrayElem} {ts : List Ty}, HasTupleElems Γ Φ elems ts Φ' →
      ∀ el ∈ elems, ∃ e, el = .expr e
  | _, _, [], _, _ => fun _ hel => by cases hel
  | _, _, _ :: _, _, h => by
    cases h with
    | expr _ _ hrest =>
      intro el hel
      rcases List.mem_cons.mp hel with rfl | hel
      · exact ⟨_, rfl⟩
      · exact hrest.exprs el hel

theorem PropDef.initsInFragment_props {props : List PropDef} (h : PropDef.initsInFragment props = true) :
    PropsIn FragmentExpr props := by
  induction props with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    intro q hq
    match p, h with
    | .init (.lit k) e, h =>
      simp only [PropDef.initsInFragment, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl ⟨k, e, rfl, h.1⟩
      · exact ih h.2 q hq
    | .method .method (.lit k) g, h =>
      simp only [PropDef.initsInFragment, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr ⟨k, g, rfl, h.1⟩
      · exact ih h.2 q hq
    | .init (.computed _) _, h | .spread _, h | .method .get .., h | .method .set .., h
    | .method .method (.computed _) _, h => simp [PropDef.initsInFragment] at h

/-- The place an identifier target denotes: its variable. -/
theorem HasPlace.ident_inv {Γ : Ctx} {Φ : Flow} {x : String} {pl : Place} {r w : Ty} {Φ₁ : Fl}
    (h : HasPlace Γ (some Φ) (.ident x) pl r w Φ₁) :
    ∃ vt, Γ.lookup x = some vt ∧ vt.mutable = true ∧ Φ.typeOf Γ x = some r ∧ pl = .var x ∧
      w = vt.ty ∧ Φ₁ = some Φ := by
  cases h with
  | var hx hm _ hr => exact ⟨_, hx, hm, hr, rfl, rfl, rfl⟩

/-- Expressions of the fragment are safe when evaluated with a name: an anonymous function gets
the name, and anything else evaluates as itself. -/
theorem namedSafe {k : Nat} (ih : ExprSafe FragmentExpr k) : NamedSafe FragmentExpr k := by
  intro Γ σ Φ e τ Φt Φf W s env name hfo hd hc ht
  by_cases hun : e.unnamed = true
  · rw [evalNamed_unnamed hun]
    exact ih hfo hd hc ht
  · obtain ⟨nm, ps, r, b, kd, rfl⟩ : ∃ nm ps r b kd, e = .function (.mk nm ps r b kd) := by
      cases e <;> simp_all [Expr.unnamed, FragmentExpr, Expr.inFragment]
      rename_i f
      rcases f with ⟨nm, ps, r, b, kd⟩
      exact ⟨_, _, _, _, _, rfl⟩
    cases nm with
    | some _ => simp [Expr.unnamed] at hun
    | none =>
      obtain ⟨F, hkd, hwF, hf, hsub, rfl, rfl⟩ := hd.function_inv _ rfl Φ rfl
      have heval : evalNamed (k + 1) env (.function (.mk none ps r b kd)) name =
          makeClosure (.mk none ps r b kd) env name := by
        simp only [evalNamed]
      rw [heval]
      simp only [FragmentExpr, Expr.inFragment] at hfo
      simp only [Expr.summary] at hc ⊢
      refine (makeClosure_out ht hfo hkd hf hwF hc).mono (fun _ h => h) (fun h => h) (fun _ h => h)
        (fun W' v s' _ ⟨hv, hty, hfl⟩ => ⟨hv, hty.of_subtype (sub_subst σ _ _ hsub), ?_⟩)
      simp only [ite_self]
      exact FlowOK.congr hfl rfl rfl


set_option maxHeartbeats 8000000 in
/-- The induction step for expressions: safety at fuel `k + 1` from safety at every smaller fuel and
that of calls with fuel `k` and less, by recursion over the derivation for subsumption. -/
theorem fragment_step {k : Nat} (ih : ∀ j ≤ k, ExprSafe FragmentExpr j) (hcall : CallSafe k)
    (hcalls : ∀ j < k, CallSafe j)
    {Γ : Ctx} {Φ' : Fl}
    {e : Expr} {τ : Ty} {Φt Φf : Fl} (hd : HasType Γ Φ' e τ Φt Φf) :
    ∀ (Φ : Flow) (σ : List (String × Ty)) (W : StoreTy) (s : State) (env : EnvLoc), some Φ = Φ' →
      FragmentExpr e → Γ.Covers e.summary → Typed W s env Γ σ Φ →
      Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr (k + 1) env e) s) := by
  have ihk : ExprSafe FragmentExpr k := ih k (Nat.le_refl k)
  has_type_rec (fun Γ Φ' e τ Φt Φf _ => ∀ (Φ : Flow) (σ : List (String × Ty)) (W : StoreTy)
      (s : State) (env : EnvLoc), some Φ = Φ' → FragmentExpr e → Γ.Covers e.summary →
      Typed W s env Γ σ Φ →
      Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr (k + 1) env e) s)) using hd
  case dead => intro _ _ _ _ _ _ _ _ hΦ; cases hΦ
  case subsume =>
    intro Γ Φ e s t f τ _ hsub ihd Φ₀ σ W st env hΦ hfo hc ht
    exact (ihd Φ₀ σ W st env hΦ hfo hc ht).mono (fun _ h => h) (fun h => h) (fun _ h => h)
      (fun _ _ _ _ ⟨hv, hty, hf⟩ => ⟨hv, hty.of_subtype (sub_subst σ _ _ hsub), hf⟩)
  case num => intro n l Γ Φ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_num hl ht
  case negLit => intro n l Γ Φ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_negLit hl ht
  case nan => intro n Γ Φ _ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_nan ht
  case str => intro Γ Φ str Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_str ht
  case bool => intro Γ Φ b Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_bool ht
  case null => intro Γ Φ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_null ht
  case undefined => intro Γ Φ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_undefined ht
  case template =>
    intro strs subs Γ Φ Φ' hl hd _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment] at hfo
    exact safe_template ihk hl (Expr.listInFragment_mem hfo) hd hc ht
  case ident =>
    intro Γ x vt Φ τ hx _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_ident hx hτ ht
  case this => intro Γ Φ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_this ht
  case numeric =>
    intro op Γ Φ e τ t f hop he hsub _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_numeric ihk hop hfo he hsub hc ht
  case not =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_not ihk hfo he hc ht
  case typeof =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_typeof ihk hfo he hc ht
  case void =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_void ihk hfo he hc ht
  case binary =>
    intro Γ Φ a s at' af b t bt bf op τ hda hdb hop _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_binary ihk hfo.1 hfo.2 hda hdb hop hc ht
  case boundLt =>
    intro i I Γ Φ s t f a e ro hI hdi hsub _ hτ _ Φ₀ σ W st env hΦ hfo _ ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_boundLt ihk hfo.1 hI hdi hsub hτ ht
  case boundGt =>
    intro i I Γ Φ s t f a e ro hI hdi hsub _ hτ _ Φ₀ σ W st env hΦ hfo _ ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_boundGt ihk hfo.2 hI hdi hsub hτ ht
  case lengthZero =>
    intro op eq z Φ a Γ e ro hop hz _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_lengthZero hop hz hτ ht
  case eqTypeof =>
    intro op eq Γ x vt Φ τ tag hop hx _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqTypeof hop hx hτ ht
  case eqLit =>
    intro op eq Γ x vt Φ τ l v hop hx _ hτ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqLit hop hx hτ hl ht
  case eqNullish =>
    intro op eq Γ x vt Φ τ l hop hx _ hτ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqNullish hop hx hτ hl ht
  case eqField =>
    intro op eq Γ x vt Φ τ fname ft l v hop hx _ hτ hrf hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqField hop hx hτ hrf hl ht
  case and =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_and ihk hfo.1 hfo.2 hda hdb hc ht
  case or =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_or ihk hfo.1 hfo.2 hda hdb hc ht
  case nullish =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_nullish ihk hfo.1 hfo.2 hda hdb hc ht
  case cond =>
    intro Γ Φ c s ct cf a t at' af b u bt bf hdc hda hdb _ _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_cond ihk hfo.1.1 hfo.1.2 hfo.2 hdc hda hdb hc ht
  case member =>
    intro Γ Φ o s t f name τ hdo hm _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_member ihk hfo hdo hm hc ht
  case elem =>
    intro _ _ _ _ _ _ _ _ _ _ hI _ hτ _ hb _ Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_elem hI hτ hb ht
  case index =>
    intro _ _ _ _ _ _ _ _ _ _ _ hdo hdk hτ _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_index ihk hfo.1 hfo.2 hdo hdk hτ hc ht
  case seq =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_seq ihk hfo.1 hfo.2 hda hdb hc ht
  case assign =>
    intro Γ Φ target pl r w Φ₁ v s t f hpl hdv hsub _ _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    cases target with
    | ident x =>
      obtain ⟨vt, hx, hmut, _, rfl, rfl, rfl⟩ := hpl.ident_inv
      cases k with
      | zero =>
        simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ k =>
        have ihk' : ExprSafe FragmentExpr k := ih k (Nat.le_succ k)
        simp only [FragmentExpr, Expr.inFragment] at hfo
        exact safe_assign_var (namedSafe ihk') hx hmut hfo hdv hsub hc ht
    | member o name =>
      cases hpl with
      | prop hdo hw _ =>
        cases k with
        | zero =>
          simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef]
          rw [run_bind, run_throw]; trivial
        | succ j =>
          simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
          exact safe_assign_prop (ih j (by omega)) (ih (j + 1) (by omega)) hfo.1 hfo.2 hdo hw hdv hsub hc ht
    | index o key =>
      cases k with
      | zero =>
        simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ j =>
        simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
        cases hpl with
        | elem hI _ hτ _ hb => exact safe_assign_elem (ih (j + 1) (by omega)) hfo.2 hI hτ hb hdv hsub hc ht
        | tupleElem hdo hl hi hts =>
          exact safe_assign_tuple (ih j (by omega)) (ih (j + 1) (by omega)) hfo.1.1 hfo.2 hdo hl hi hts hdv
            hsub hc ht
    | array => cases hpl
    | object => cases hpl
    | _ => simp [FragmentExpr, Expr.inFragment] at hfo
  case assignOp =>
    intro Γ Φ target pl r w Φ₁ v s t f op τ hpl hdv hop hsub _ _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    cases target with
    | ident x =>
      obtain ⟨vt, hx, hmut, hr, rfl, rfl, rfl⟩ := hpl.ident_inv
      cases k with
      | zero =>
        simp only [evalExpr, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ k =>
        simp only [FragmentExpr, Expr.inFragment] at hfo
        exact safe_assignOp_var ihk hx hmut hr hfo hdv hop hsub hc ht
    | member o name =>
      cases hpl with
      | prop hdo hw hr =>
        cases k with
        | zero =>
          simp only [evalExpr, evalRef]
          rw [run_bind, run_throw]; trivial
        | succ j =>
          simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
          exact safe_assignOp_prop (ih j (by omega)) (ih (j + 1) (by omega)) hfo.1 hfo.2 hdo hw hr hdv hop hsub hc
            ht
    | index o key =>
      cases k with
      | zero =>
        simp only [evalExpr, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ j =>
        simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
        cases hpl with
        | elem hI _ hτ _ hb => exact safe_assignOp_elem (ih (j + 1) (by omega)) hfo.2 hI hτ hb hdv hop hsub hc ht
        | tupleElem hdo hl hi hts =>
          exact safe_assignOp_tuple (ih j (by omega)) (ih (j + 1) (by omega)) hfo.1.1 hfo.2 hdo hl hi hts hdv
            hop hsub hc ht
    | _ => simp [FragmentExpr, Expr.inFragment] at hfo
  case update =>
    intro Γ Φ target pl r w Φ₁ n incr pre hpl hr hn hsub _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    cases target with
    | ident x =>
      obtain ⟨vt, hx, hmut, hτ, rfl, rfl, rfl⟩ := hpl.ident_inv
      cases k with
      | zero =>
        simp only [evalExpr, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ k =>
        exact safe_update_var hx hmut hτ hr hn hsub ht
    | member o name =>
      cases hpl with
      | prop hdo hw hrf =>
        cases k with
        | zero =>
          simp only [evalExpr, evalRef]
          rw [run_bind, run_throw]; trivial
        | succ j =>
          simp only [FragmentExpr, Expr.inFragment] at hfo
          exact safe_update_prop (ih j (by omega)) hfo hdo hw hrf hr hn hsub hc ht
    | index o key =>
      cases k with
      | zero =>
        simp only [evalExpr, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ j =>
        simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
        cases hpl with
        | elem hI _ hτ _ hb => exact safe_update_elem hI hτ hb hr hn hsub ht
        | tupleElem hdo hl hi hts => exact safe_update_tuple (ih j (by omega)) hfo.1 hdo hl hi hts hr hn hsub hc ht
    | _ => simp [FragmentExpr, Expr.inFragment] at hfo
  case function =>
    intro f Γ F Φ hkd hfresh hwF hf _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    rcases f with ⟨nm, ps, r, b, kd⟩
    cases nm with
    | none =>
      simp only [FragmentExpr, Expr.inFragment] at hfo
      exact safe_function hfo (hkd.imp id (·.1)) hwF hf hc ht
    | some x =>
      cases kd with
      | normal =>
        exact safe_named_function (by simpa [FragmentExpr, Expr.inFragment] using hfo) hfresh hwF hf hc ht
      | _ => simp [FragmentExpr, Expr.inFragment] at hfo
  case array =>
    intro elems Γ Φ τ Φ' hde _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    simp only [FragmentExpr, Expr.inFragment] at hfo
    exact safe_array_lit ih (ArrayElem.elemsInFragment_mem hfo) hde hc ht
  case object =>
    intro _ _ _ _ _ _ hprops hso _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    simp only [FragmentExpr, Expr.inFragment] at hfo
    exact safe_object_lit (fun j' hj => namedSafe (ih j' (by omega))) (PropDef.initsInFragment_props hfo)
      hprops hso hc ht
  case tuple =>
    intro elems Γ Φ ts Φ' hde _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    simp only [FragmentExpr, Expr.inFragment] at hfo
    exact safe_tuple_lit ih (fun el hel => by
      obtain ⟨e, he, hPe⟩ := ArrayElem.elemsInFragment_mem hfo el hel
      obtain ⟨e', rfl⟩ := hde.exprs el hel
      rcases he with he | he <;> cases he
      exact ⟨e, rfl, hPe⟩) hde hc ht
  case callMethod =>
    intro o s ot of m tps recv ps rest res targs args Φa Γ Φ hdo hm hlen hwf hav hr ha _ _ _ Φ₀ σ W st env
      hΦ hfo hc ht
    cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_callMethod ih (fun n hn => argsSafe fun j hj => ih j (by omega)) hcall hcalls
      (fun _ _ _ h => builtinCallOK_callback h) hfo.1
      (ArrayElem.elemsInFragment_mem hfo.2) hdo hm hlen hwf hav hr ha hc ht
  case isArray =>
    intro va vt τ Γ Φ a x c ha _ hta hx _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_isArray ha hta hx hτ ht
  case construct =>
    intro callee n c t f ps args Φa Γ Φ hdc hps hlen ha _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    exact safe_construct ih (fun n hn => argsSafe fun j hj => ih j (by omega)) hfo.1
      (ArrayElem.elemsInFragment_mem hfo.2) hdc hps hlen ha hc ht
  case call =>
    intro callee tps recv ps rest res targs args Φa Γ Φ ct cf hpr hdf hlen hwf hav hr ha _ _ _ Φ₀ σ W st env
      hΦ hfo hc ht
    cases hΦ
    simp only [FragmentExpr, Expr.inFragment, Bool.and_eq_true] at hfo
    have he : (∃ x, callee = .ident x) ∨ callee.isValueRef = true := by
      cases callee <;> simp_all [isPropRef, Expr.isValueRef, Expr.inFragment]
    exact safe_call ih (fun n hn => argsSafe fun j hj => ih j (by omega)) hcall he hfo.1
      (ArrayElem.elemsInFragment_mem hfo.2) hdf hlen hwf hav hr ha hc ht
  case destructure =>
    intro target Γ Φ v sv t f Φ₁ hpat hdv ha _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    exact safe_destructureAssign ih (fun j hj => namedSafe (ih j (by omega))) hpat hfo hdv ha hc ht
  all_goals intros
  all_goals first
    | trivial
    | (rename_i hfo _ _; simp [FragmentExpr, Expr.inFragment] at hfo)


end JS.Types


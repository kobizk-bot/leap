import JS.Types.Judgment

/-!
# Typed code lies in the fragment

Every part of a typed statement list is of a kind the typing judgment types, and the code it does
not type is required to lie in the fragment: typed code is code of the fragment.
-/

namespace JS.Types

theorem litExprTy_inFragment {e : Expr} {t : Ty} (h : litExprTy e = some t) : e.inFragment = true := by
  cases e <;> simp_all [litExprTy, Expr.inFragment]

theorem nullishLit_inFragment {e : Expr} (h : isNullishLit e = true) : e.inFragment = true := by
  cases e <;> simp_all [isNullishLit, Expr.inFragment]

theorem elemTargetInFragment_target {e : Expr} (h : e.targetInFragment = true) : e.elemTargetInFragment = true := by
  cases e with
  | assign op => cases op <;> simp_all [Expr.targetInFragment]
  | _ => simp_all [Expr.targetInFragment, Expr.elemTargetInFragment]

theorem fragment_function {f : Function} (hk : f.kind = .normal ∨ (f.kind = .arrow ∧ f.name = none))
    (h : f.inFragment = true) : (Expr.function f).inFragment = true := by
  rcases f with ⟨nm, ps, r, b, kd⟩
  simp only [Function.kind, Function.name] at hk
  rcases hk with rfl | ⟨rfl, rfl⟩
  · cases nm <;> simp_all [Expr.inFragment]
  · simp_all [Expr.inFragment]

theorem fragment_assign_place {Γ : Ctx} {Φ Φ₁ : Fl} {op : Option BinaryOp} {t v : Expr} {pl : Place} {r w : Ty}
    (hp : HasPlace Γ Φ t pl r w Φ₁) (ht : t.targetInFragment = true) (hv : v.inFragment = true) :
    (Expr.assign op t v).inFragment = true := by
  cases hp <;> cases op <;> simp_all [Expr.inFragment, Expr.targetInFragment]

theorem fragment_update_place {Γ : Ctx} {Φ Φ₁ : Fl} {i p : Bool} {t : Expr} {pl : Place} {r w : Ty}
    (hp : HasPlace Γ Φ t pl r w Φ₁) (ht : t.targetInFragment = true) :
    (Expr.update i p t).inFragment = true := by
  cases hp <;> simp_all [Expr.inFragment, Expr.targetInFragment]

theorem fragment_assign_pattern {t v : Expr} (hp : t.isPattern = true) (ht : t.targetInFragment = true)
    (hv : v.inFragment = true) : (Expr.assign none t v).inFragment = true := by
  cases t <;> simp_all [Expr.isPattern, Expr.inFragment, Expr.targetInFragment]

theorem casesInFragment_of : ∀ {cases : List (Option Expr × List Stmt)},
    cases.all (fun c => c.1.all (litExprTy · |>.isSome)) = true →
    (cases.flatMap (·.2)).all (!· matches .decl ..) = true → (∀ c ∈ cases, Stmt.listInFragment c.2 = true) →
    Stmt.casesInFragment cases = true
  | [], _, _, _ => rfl
  | (t, body) :: cs, hl, hn, hb => by
    simp only [List.all_cons, List.flatMap_cons, List.all_append, Bool.and_eq_true] at hl hn
    simp only [Stmt.casesInFragment, Bool.and_eq_true]
    refine ⟨⟨⟨?_, hb (t, body) (by simp)⟩, hn.1⟩, casesInFragment_of hl.2 hn.2 fun c hc => hb c (by simp [hc])⟩
    cases t with
    | none => rfl
    | some e =>
      simp only [Option.all_some, Option.isSome_iff_exists] at hl
      obtain ⟨_, he⟩ := hl.1
      exact litExprTy_inFragment he

set_option maxHeartbeats 8000000 in
/-- A typed statement list is of the fragment. -/
theorem HasStmts.fragment {Γ : Ctx} {Φ : Fl} {ss : List Stmt} {Φ' : Fl} {J : Jumps}
    (h : HasStmts Γ Φ ss Φ' J) : Stmt.listInFragment ss = true := by
  apply HasStmts.rec
    (motive_1 := fun _ _ e _ _ _ _ => e.inFragment = true)
    (motive_2 := fun _ _ es _ _ => Expr.listInFragment es = true)
    (motive_3 := fun _ _ es _ _ _ => ArrayElem.elemsInFragment es = true)
    (motive_4 := fun _ _ es _ _ _ => ArrayElem.elemsInFragment es = true)
    (motive_5 := fun _ _ ps _ _ _ => PropDef.initsInFragment ps = true)
    (motive_6 := fun _ _ args _ _ _ _ => ArrayElem.elemsInFragment args = true)
    (motive_7 := fun _ _ e _ _ _ _ _ => e.targetInFragment = true)
    (motive_8 := fun _ _ p _ _ _ _ => p.inFragment = true)
    (motive_9 := fun _ _ _ _ _ es rest _ _ => Pattern.elemsInFragment es = true ∧ Pattern.optInFragment rest = true)
    (motive_10 := fun _ _ _ ps _ _ => Pattern.propsInFragment ps = true)
    (motive_11 := fun _ _ ps _ _ _ => Pattern.listInFragment ps = true)
    (motive_12 := fun _ _ r _ _ _ => Pattern.optInFragment r = true)
    (motive_13 := fun _ _ _ ds _ _ => Stmt.declsInFragment ds = true)
    (motive_14 := fun _ f _ _ => f.inFragment = true)
    (motive_15 := fun _ _ body _ _ _ => Stmt.listInFragment body = true)
    (motive_16 := fun _ _ ss _ _ _ => Stmt.listInFragment ss = true)
    (motive_17 := fun _ _ _ s _ _ _ => s.inFragment = true)
    (motive_18 := fun _ _ _ _ cs _ _ _ => ∀ c ∈ cs, Stmt.listInFragment c.2 = true)
    (motive_19 := fun _ _ _ st _ _ _ => ∀ init t u b, st = .for init t u b →
      Stmt.optExprInFragment t = true ∧ Stmt.optExprInFragment u = true ∧ b.inFragment = true)
    (motive_20 := fun _ _ c _ _ _ => Stmt.optExprInFragment c = true)
    (motive_21 := fun _ _ u _ _ => Stmt.optExprInFragment u = true)
    (motive_22 := fun _ _ h _ _ _ => Stmt.handlerInFragment h = true)
    (motive_23 := fun _ _ e _ _ _ => e.targetInFragment = true)
    (motive_24 := fun _ _ e _ _ _ => e.elemTargetInFragment = true)
    (motive_25 := fun _ _ _ _ es _ _ => ArrayElem.targetsInFragment es = true)
    (motive_26 := fun _ _ _ ps _ _ => PropDef.targetsInFragment ps = true)
    (t := h)
  case switch =>
    intros
    simp only [Stmt.inFragment, Bool.and_eq_true]
    exact ⟨‹_›, casesInFragment_of ‹_› ‹_› ‹_›⟩
  all_goals intros
  all_goals try simp_all [Expr.inFragment, Expr.listInFragment, Expr.targetInFragment,
    Expr.elemTargetInFragment, ArrayElem.targetsInFragment, PropDef.targetsInFragment,
    ArrayElem.elemsInFragment, PropDef.initsInFragment, Pattern.inFragment, Pattern.elemsInFragment,
    Pattern.optInFragment, Pattern.propsInFragment, Pattern.listInFragment, Function.inFragment,
    Stmt.inFragment, Stmt.declsInFragment, Stmt.listInFragment, Stmt.handlerInFragment,
    Stmt.finInFragment, Stmt.optExprInFragment, Stmt.optInFragment]
  case function => exact fragment_function ‹_› ‹_›
  case eqLit => exact litExprTy_inFragment ‹_›
  case eqField => exact litExprTy_inFragment ‹_›
  case eqNullish => exact nullishLit_inFragment ‹_›
  case assign => exact fragment_assign_place ‹_› ‹_› ‹_›
  case destructure => exact fragment_assign_pattern ‹_› ‹_› ‹_›
  case assignOp => exact fragment_assign_place ‹_› ‹_› ‹_›
  case update => exact fragment_update_place ‹_› ‹_›
  case mk => exact or_assoc.mpr ‹_›
  case target => exact elemTargetInFragment_target ‹_›
  case cons =>
    rename_i hb c hcs hc
    obtain ⟨a, b⟩ := c
    rcases hc with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hb
    · exact hcs a b h
  all_goals
    obtain h | h := ‹_ = DeclKind.let ∨ _ = DeclKind.const› <;> subst h <;>
      simp_all [Stmt.inFragment]

/-- A typed module is of the fragment. -/
theorem HasModule.fragment {p : Program} {D : List (List (String × VarTy))} {i : Nat}
    {decls : List (String × VarTy)} {sig : List (String × Ty)} {pm : ProgramModule}
    (h : HasModule p D i decls sig) (hpm : p.modules[i]? = some pm) :
    Stmt.listInFragment pm.module.body = true := by
  cases h with
  | mk hpm' hm _ _ _ _ _ _ _ _ _ _ _ _ _ hbody =>
    rw [hpm] at hpm'
    cases hpm'
    subst hm
    exact hbody.fragment

end JS.Types

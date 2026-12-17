import JS.Types.Metatheory.Subtyping
import JS.Types.Metatheory.Substitution
import JS.Types.Metatheory.Strings

namespace JS.Types

def ObjTy.typeofTag : ObjTy → String
  | .function _ | .builtin _ _ | .intrinsic _ => "function"
  | _ => "object"

theorem sub_view_typeof {d : ObjTy} {t : Ty} {tag : String}
    (hf : ∀ F, (d = .function F ∨ ∃ name, d = .builtin name F) → ∃ a r ps rest res, F = .fn a r ps rest res)
    (hs : sub d.view t = true) (ht : t.typeofTag = some tag) : tag = d.typeofTag := by
  cases d with
  | record fs =>
    cases t <;> try (solve | simp_all [Ty.typeofTag, ObjTy.typeofTag])
    all_goals simp_all [Ty.typeofTag, ObjTy.view, sub.eq_def]
  | array e =>
    cases t <;> try (solve | simp_all [Ty.typeofTag, ObjTy.typeofTag])
    all_goals simp_all [Ty.typeofTag, ObjTy.view, sub.eq_def]
  | tuple es =>
    cases t <;> try (solve | simp_all [Ty.typeofTag, ObjTy.typeofTag])
    all_goals simp_all [Ty.typeofTag, ObjTy.view, sub.eq_def]
  | function F =>
    obtain ⟨a, r, ps, rest, res, rfl⟩ := hf F (.inl rfl)
    cases t <;> try (solve | simp_all [Ty.typeofTag, ObjTy.typeofTag])
    all_goals simp_all [Ty.typeofTag, ObjTy.view, sub.eq_def]
  | builtin name F =>
    obtain ⟨a, r, ps, rest, res, rfl⟩ := hf F (.inr ⟨name, rfl⟩)
    cases t <;> try (solve | simp_all [Ty.typeofTag, ObjTy.typeofTag])
    all_goals simp_all [Ty.typeofTag, ObjTy.view, sub.eq_def]
  | intrinsic name =>
    rcases ObjTy.intrinsic_view_sub hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp_all [Ty.typeofTag, ObjTy.typeofTag]

private theorem typeOf_object {s : State} {l : Loc} {o : Obj} (ho : s.obj? l = some o) :
    (typeOf (.object l)).run s =
      (.ok (JSString.ofString (if o.kind matches .closure _ | .builtin _ | .builtinClosure _ then "function" else "object")), s) := by
  simp only [typeOf, isCallable, getObj, ExceptT.run, ExceptT.bind, ExceptT.pure,
    ExceptT.mk, ExceptT.bindCont, StateT.bind, bind, pure]
  rw [show (get : M State) s = (.ok s, s) from rfl]
  dsimp only
  rw [ho]
  dsimp only
  unfold StateT.pure
  cases hk : o.kind <;> simp [hk, pure]

private theorem typeOf_object_none {s : State} {l : Loc} (ho : s.obj? l = none) :
    (typeOf (.object l)).run s = (.error (.unsupported s!"dangling object reference {l}"), s) := by
  simp only [typeOf, isCallable, getObj, ExceptT.run, ExceptT.bind, ExceptT.pure,
    ExceptT.mk, ExceptT.bindCont, StateT.bind, bind, pure]
  rw [show (get : M State) s = (.ok s, s) from rfl]
  dsimp only
  rw [ho]
  rfl

private theorem result_tag_eq {s : State} {x y : String}
    (h : ((Except.ok (JSString.ofString x) : Except Abort JSString), s) = (.ok (JSString.ofString y), s)) :
    x = y := by
  have hh := Except.ok.inj (congrArg Prod.fst h)
  simpa using congrArg JSString.toString hh

theorem typeofTy_sound {W : StoreTy} {s : State} {v : Value} {tag : String} {t : Ty}
    (hr : (typeOf v).run s = (.ok (JSString.ofString tag), s)) (ht : typeofTy tag = some t) :
    ValueHasType W v t := by
  cases v with
  | object l =>
    cases ho : s.obj? l with
    | none => rw [typeOf_object_none ho] at hr; cases congrArg Prod.fst hr
    | some o =>
      rw [typeOf_object ho] at hr
      have hh := result_tag_eq hr
      rw [← hh] at ht
      split at ht <;> simp [typeofTy] at ht
  | undefined =>
    have hh : "undefined" = tag := result_tag_eq hr
    subst tag; cases ht; rfl
  | null =>
    have hh : "object" = tag := result_tag_eq hr
    subst tag; simp [typeofTy] at ht
  | bool b =>
    have hh : "boolean" = tag := result_tag_eq hr
    subst tag; cases ht; exact ⟨b, rfl⟩
  | number n =>
    have hh : "number" = tag := result_tag_eq hr
    subst tag; cases ht; exact ⟨n, rfl⟩
  | string str =>
    have hh : "string" = tag := result_tag_eq hr
    subst tag; cases ht; exact ⟨str, rfl⟩
  | symbol _ =>
    have hh : "symbol" = tag := result_tag_eq hr
    subst tag; simp [typeofTy] at ht

private theorem ObjOK.typeof {W : StoreTy} {s : State} {l : Loc} {o : Obj} {d : ObjTy}
    (ho : s.obj? l = some o) (hok : ObjOK W s o d) :
    (typeOf (.object l)).run s = (.ok (JSString.ofString d.typeofTag), s) := by
  rw [typeOf_object ho]
  cases d with
  | record fs => simp [ObjTy.typeofTag, hok.1]
  | array e => obtain ⟨⟨len, hk, _⟩, _⟩ := hok; simp [ObjTy.typeofTag, hk]
  | tuple es => simp [ObjTy.typeofTag, hok.1.1]
  | function F =>
    have hk := hok.2
    cases he : o.kind <;> simp_all [ObjTy.typeofTag]
  | builtin name F => simp [ObjTy.typeofTag, hok.2]
  | intrinsic name => simp [ObjTy.typeofTag, hok.1]

/-- A type with a fixed typeof tag agrees with the reference semantics. -/
theorem ValueHasType.typeofTag {W : StoreTy} {s : State} {v : Value} {t : Ty} {tag : String}
    (hs : StoreOK W s) (hv : ValueHasType W v t) (ht : t.typeofTag = some tag) :
    (typeOf v).run s = (.ok (JSString.ofString tag), s) := by
  have ref (l : Loc) (d : ObjTy) (hw : W.objs l = some d) (hst : sub d.view t = true)
      (he : v = .object l) : (typeOf v).run s = (.ok (JSString.ofString tag), s) := by
    obtain ⟨o, ho, hok⟩ := hs.objs l d hw
    have hf : ∀ F, (d = .function F ∨ ∃ name, d = .builtin name F) →
        ∃ a r ps rest res, F = .fn a r ps rest res := by
      rintro F (hd | ⟨name, hd⟩) <;> subst d <;> exact hok.1
    rw [sub_view_typeof hf hst ht, he]
    exact hok.typeof ho
  cases t with
  | never | unknown | var _ | union _ => simp [Ty.typeofTag] at ht
  | undefined | null => subst v; cases ht; rfl
  | boolean => obtain ⟨b, rfl⟩ := hv; cases ht; rfl
  | number => obtain ⟨n, rfl⟩ := hv; cases ht; rfl
  | nat => obtain ⟨n, rfl, _⟩ := hv; cases ht; rfl
  | string => obtain ⟨str, rfl⟩ := hv; cases ht; rfl
  | lit l =>
    cases l with
    | bool b => subst v; cases ht; rfl
    | str str => subst v; cases ht; rfl
    | num n => obtain ⟨m, rfl, _⟩ := hv; cases ht; rfl
  | array _ _ | tuple _ _ | object _ | fn _ _ _ _ _ | intrinsic _ _ =>
    obtain ⟨l, d, he, hw, hst⟩ := hv
    exact ref l d hw hst he

theorem Ty.typeofTag_subst {t : Ty} {tag : String} (h : t.typeofTag = some tag) (σ : List (String × Ty)) :
    (t.subst σ).typeofTag = some tag := by
  cases t <;> simp_all [Ty.subst, Ty.typeofTag]

private theorem typeofTy_subst {tag : String} {t : Ty} (h : typeofTy tag = some t) (σ : List (String × Ty)) :
    t.subst σ = t := by
  unfold typeofTy at h
  split at h <;> first | contradiction | (cases h; simp [Ty.subst])

private def typeofMember (tag : String) (pass : Bool) (m : Ty) : Option Ty :=
  match m.typeofTag with
  | some tag' => if (tag' == tag) == pass then some m else none
  | none => if pass && m == .unknown then (typeofTy tag).orElse fun _ => some m else some m

/-- Both typeof branches retain every value whose observed tag gives that branch's result. -/
theorem ValueHasType.narrowTypeof {W : StoreTy} {s : State} {v : Value} {t : Ty}
    {actual tag : String} {pass : Bool} (hs : StoreOK W s) (hv : ValueHasType W v t)
    (hr : (typeOf v).run s = (.ok (JSString.ofString actual), s)) (he : (actual == tag) = pass) :
    ValueHasType W v (t.narrowTypeof tag pass) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.members_iff W v t).mp hv
  unfold Ty.narrowTypeof
  rw [ValueHasType.ofMembers_iff]
  change ∃ u ∈ t.members.filterMap (typeofMember tag pass), ValueHasType W v u
  have keep (u : Ty) (hu : typeofMember tag pass m = some u) (ht : ValueHasType W v u) :
      ∃ u ∈ t.members.filterMap (typeofMember tag pass), ValueHasType W v u :=
    ⟨u, List.mem_filterMap.mpr ⟨m, hm, hu⟩, ht⟩
  cases ht : m.typeofTag with
  | some mt =>
    have hr' := hv.typeofTag hs ht
    have hh := result_tag_eq (hr.symm.trans hr')
    subst actual
    exact keep m (by simp [typeofMember, ht, he]) hv
  | none =>
    by_cases hmu : m = .unknown
    · subst m
      cases pass with
      | false => exact keep .unknown (by simp [typeofMember, Ty.typeofTag]) trivial
      | true =>
        have hh := beq_iff_eq.mp he
        subst actual
        cases hty : typeofTy tag with
        | none => exact keep .unknown (by simp [typeofMember, Ty.typeofTag, hty]) trivial
        | some u => exact keep u (by simp [typeofMember, Ty.typeofTag, hty]) (typeofTy_sound hr hty)
    · exact keep m (by simp [typeofMember, ht, hmu]) hv

theorem ValueHasType.narrowTypeof_subst {σ : List (String × Ty)} {W : StoreTy} {s : State} {v : Value} {t : Ty}
    {actual tag : String} {pass : Bool} (hs : StoreOK W s) (hv : ValueHasType W v (t.subst σ))
    (hr : (typeOf v).run s = (.ok (JSString.ofString actual), s)) (he : (actual == tag) = pass) :
    ValueHasType W v ((t.narrowTypeof tag pass).subst σ) := by
  obtain ⟨m, hm, hv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
  unfold Ty.narrowTypeof
  rw [ValueHasType.subst_ofMembers_iff]
  change ∃ u ∈ t.members.filterMap (typeofMember tag pass), ValueHasType W v (u.subst σ)
  have keep (u : Ty) (hu : typeofMember tag pass m = some u) (ht : ValueHasType W v (u.subst σ)) :
      ∃ u ∈ t.members.filterMap (typeofMember tag pass), ValueHasType W v (u.subst σ) :=
    ⟨u, List.mem_filterMap.mpr ⟨m, hm, hu⟩, ht⟩
  cases ht : m.typeofTag with
  | some mt =>
    have hr' := hv.typeofTag hs (Ty.typeofTag_subst ht σ)
    have hh := result_tag_eq (hr.symm.trans hr')
    subst actual
    exact keep m (by simp [typeofMember, ht, he]) hv
  | none =>
    by_cases hmu : m = .unknown
    · subst m
      cases pass with
      | false => exact keep .unknown (by simp [typeofMember, Ty.typeofTag]) (by simp [Ty.subst, ValueHasType])
      | true =>
        have hh := beq_iff_eq.mp he
        subst actual
        cases hty : typeofTy tag with
        | none => exact keep .unknown (by simp [typeofMember, Ty.typeofTag, hty]) (by simp [Ty.subst, ValueHasType])
        | some u => exact keep u (by simp [typeofMember, Ty.typeofTag, hty]) (by rw [typeofTy_subst hty σ]; exact typeofTy_sound hr hty)
    · exact keep m (by simp [typeofMember, ht, hmu]) hv

/-- Every typeof result is an ASCII tag, even when compared to an arbitrary UTF-16 string. -/
theorem typeOf_ascii {s : State} {v : Value} {actual : String}
    (hr : (typeOf v).run s = (.ok (JSString.ofString actual), s)) :
    ∀ c ∈ actual.toList, c.toNat < 128 := by
  cases v with
  | undefined => have hh : "undefined" = actual := result_tag_eq hr; rw [← hh]; decide
  | null => have hh : "object" = actual := result_tag_eq hr; rw [← hh]; decide
  | bool _ => have hh : "boolean" = actual := result_tag_eq hr; rw [← hh]; decide
  | number _ => have hh : "number" = actual := result_tag_eq hr; rw [← hh]; decide
  | string _ => have hh : "string" = actual := result_tag_eq hr; rw [← hh]; decide
  | symbol _ => have hh : "symbol" = actual := result_tag_eq hr; rw [← hh]; decide
  | object loc =>
    cases ho : s.obj? loc with
    | none => rw [typeOf_object_none ho] at hr; cases congrArg Prod.fst hr
    | some o =>
      rw [typeOf_object ho] at hr
      have hh := result_tag_eq hr
      rw [← hh]
      cases o.kind <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide

/-- Strict string equality agrees with equality of UTF-16 code units. -/
theorem strictlyEqual_strings (s t : JSString) :
    isStrictlyEqual (.string s) (.string t) = (s == t) := by
  apply Bool.eq_iff_iff.mpr
  simp [isStrictlyEqual]

/-- The typeof flow test accepts an arbitrary UTF-16 literal without assuming valid Unicode. -/
theorem ValueHasType.narrowTypeof_test {σ : List (String × Ty)} {W : StoreTy} {s : State}
    {v : Value} {t : Ty} {actual : String} {tag : JSString} {pass : Bool}
    (hs : StoreOK W s) (hv : ValueHasType W v (t.subst σ))
    (hr : (typeOf v).run s = (.ok (JSString.ofString actual), s))
    (he : isStrictlyEqual (.string (JSString.ofString actual)) (.string tag) = pass) :
    ValueHasType W v ((t.narrowTypeof tag.toString pass).subst σ) := by
  rw [strictlyEqual_strings, JSString.ascii_beq actual tag (typeOf_ascii hr)] at he
  exact hv.narrowTypeof_subst hs hr he

end JS.Types

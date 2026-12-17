import JS.Types.Safety.Operators

/-!
# Property reads

The prototype-chain walk of `findProperty?` as a relation (`FindsProp`), the reads of typed
objects it gives, and the outcomes of property reads in typed code: the length of an array or a
string, and the fields of records.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_get)
open _root_.JS.JSString (ofString)

/-- The property a lookup of `k` from the object at `l` finds along the prototype chain. -/
inductive FindsProp (s : State) (k : PropertyKey) : Loc → Option Property → Prop
  | own : s.obj? l = some o → o.ownProperty? k = some p → FindsProp s k l (some p)
  | root : s.obj? l = some o → o.ownProperty? k = none → o.unmodelled.contains k = false →
      o.proto = none → FindsProp s k l none
  | proto : s.obj? l = some o → o.ownProperty? k = none → o.unmodelled.contains k = false →
      o.proto = some q → FindsProp s k q r → FindsProp s k l r

theorem FindsProp.lt {s : State} {k : PropertyKey} {l : Loc} {r : Option Property}
    (h : FindsProp s k l r) : l < s.objs.size := by
  cases h with
  | own ho => exact obj?_lt ho
  | root ho => exact obj?_lt ho
  | proto ho => exact obj?_lt ho

theorem run_findProperty {W : StoreTy} {s : State} {k : PropertyKey} {l : Loc}
    {r : Option Property} (hs : StoreOK W s) (h : FindsProp s k l r) :
    run (findProperty? l k) s = (.ok r, s) := by
  rw [findProperty?, run_bind_ok run_get]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine Logic.run_bind_forIn_walk (rank := id) (P := fun cur => FindsProp s k cur r)
    (res := r) _ _ ?_ _ ?_ _ _ h ?_
  · intro y cur hp
    cases hp with
    | own ho hp =>
      left
      simp [run_bind, run_getObj ho, hp]
    | root ho hp hu hpr =>
      left
      have hu' := hu
      simp at hu'
      simp [run_bind, run_getObj ho, hp, hu', hpr]
    | proto ho hp hu hpr hq =>
      right
      refine ⟨_, (hs.cells.objs _ _ ho).proto _ hpr, hq, ?_⟩
      have hu' := hu
      simp at hu'
      simp [run_bind, run_getObj ho, hp, hu', hpr]
  · intro c; rfl
  · have := h.lt
    simp [Std.Legacy.Range.size]; exact Nat.lt_succ_of_lt this

theorem FindsProp.fieldRead {s : State} {k : PropertyKey} {l : Loc} {r : Option Property}
    {o : Obj} (h : FindsProp s k l r) (ho : s.obj? l = some o) :
    (∀ v w e c, r = some (.data v w e c) → FieldRead s k o v) ∧
      (r = none → FieldRead s k o .undefined) := by
  induction h generalizing o with
  | own ho' hp =>
    cases Option.some.inj (ho'.symm.trans ho)
    exact ⟨fun v w e c he => (by cases he; exact .own hp), fun he => (by cases he)⟩
  | root ho' hp hu hpr =>
    cases Option.some.inj (ho'.symm.trans ho)
    exact ⟨fun _ _ _ _ he => (by cases he), fun _ => .root hp hu hpr⟩
  | proto ho' hp hu hpr hq ih =>
    cases Option.some.inj (ho'.symm.trans ho)
    obtain ⟨p, hpo⟩ : ∃ p, s.obj? _ = some p := by
      cases hq with
      | own h => exact ⟨_, h⟩
      | root h => exact ⟨_, h⟩
      | proto h => exact ⟨_, h⟩
    obtain ⟨h1, h2⟩ := ih hpo
    exact ⟨fun v w e c he => .inherited hp hu hpr hpo (h1 v w e c he),
      fun he => .inherited hp hu hpr hpo (h2 he)⟩

/-- A property absent along the prototype chain is found absent. -/
theorem PrototypeLacks.finds {s : State} {k : PropertyKey} {p : Option Loc}
    (h : PrototypeLacks s k p) : ∀ q, p = some q → FindsProp s k q none := by
  induction h with
  | root => intro q h; cases h
  | @step loc o ho hown hu hrest ih =>
    intro q hq
    cases hq
    cases hpo : o.proto with
    | none => exact .root ho hown hu hpo
    | some q' => exact .proto ho hown hu hpo (ih q' hpo)

theorem run_toPropertyKey_string {call : CallFn} {str : JSString} {s : State} :
    run (toPropertyKey call (.string str)) s = (.ok (.string str), s) := rfl

theorem run_getMember_object {call : CallFn} {W : StoreTy} {s : State} {l : Loc} {str : JSString}
    {r : Option Property} (hs : StoreOK W s) (h : FindsProp s (.string str) l r) :
    run (getMember call (.object l) (.string str)) s =
      run (propertyValue call r (.object l)) s := by
  simp [getMember, run_bind, run_toPropertyKey_string, getV, getPropOf, objGet,
    run_findProperty hs h]

theorem Number.isNatValued_ofNat {n : Nat} (h : n ≤ 2^53) : Number.isNatValued (.ofNat n) = true := by
  simp only [Number.isNatValued, Number.toRat?_ofNat h, Rat.den_natCast, beq_self_eq_true,
    Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by exact_mod_cast Nat.zero_le n, by exact_mod_cast h⟩

/-- The length a typed array view reads. -/
theorem ValueHasType.array_length_finds {W : StoreTy} {s : State} {σ : List (String × Ty)}
    {v : Value} {t : Ty} (hs : StoreOK W s) (hv : ValueHasType W v (t.subst σ))
    (ht : (∃ e ro, t = .array e ro) ∨ (∃ ts ro, t = .tuple ts ro)) :
    ∃ loc len, v = .object loc ∧ len < 2^32 ∧ (s.obj? loc).map (·.kind) = some (.array len true) ∧
      FindsProp s (.string lengthKey) loc (some (.data (.number (.ofNat len)) true false false)) := by
  have hv' : (∃ l d, v = .object l ∧ W.objs l = some d ∧ ∃ e ro, sub d.view (.array e ro) = true) ∨
      (∃ l d, v = .object l ∧ W.objs l = some d ∧ ∃ ts ro, sub d.view (.tuple ts ro) = true) := by
    rcases ht with ⟨e, ro, rfl⟩ | ⟨ts, ro, rfl⟩
    · rw [Ty.subst_array] at hv
      obtain ⟨l, d, h1, h2, h3⟩ := hv
      exact .inl ⟨l, d, h1, h2, _, _, h3⟩
    · rw [Ty.subst_tuple] at hv
      obtain ⟨l, d, h1, h2, h3⟩ := hv
      exact .inr ⟨l, d, h1, h2, _, _, h3⟩
  have key {l : Loc} {d : ObjTy} (hd : W.objs l = some d) (hview : ¬ ∃ fs, d = .record fs)
      (hfn : ¬ ∃ F, d = .function F ∨ ∃ name, d = .builtin name F) (hint : ∀ n, d ≠ .intrinsic n) :
      ∃ len, len < 2^32 ∧ (s.obj? l).map (·.kind) = some (.array len true) ∧
        FindsProp s (.string lengthKey) l (some (.data (.number (.ofNat len)) true false false)) := by
    obtain ⟨o, ho, hok⟩ := hs.objs l d hd
    cases d with
    | record fs => exact absurd ⟨fs, rfl⟩ hview
    | function F => exact absurd ⟨F, .inl rfl⟩ hfn
    | builtin name F => exact absurd ⟨F, .inr ⟨name, rfl⟩⟩ hfn
    | intrinsic n => exact absurd rfl (hint n)
    | array t =>
      obtain ⟨⟨len, hk, hlen, _⟩, _⟩ := hok
      exact ⟨len, hlen, by simp [ho, hk], .own ho (by simp [Obj.ownProperty?, hk])⟩
    | tuple ts =>
      obtain ⟨⟨hk, hlen, _⟩, _⟩ := hok
      exact ⟨ts.length, hlen, by simp [ho, hk], .own ho (by simp [Obj.ownProperty?, hk])⟩
  rcases hv' with ⟨l, d, rfl, hd, e, ro, hview⟩ | ⟨l, d, rfl, hd, ts, ro, hview⟩
  · obtain ⟨len, hlen, hf⟩ := key hd
      (by rintro ⟨fs, rfl⟩; cases ro <;> simp [ObjTy.view, sub] at hview)
      (by rintro ⟨F, rfl | ⟨_, rfl⟩⟩ <;> obtain ⟨o, _, hok⟩ := hs.objs l _ hd <;>
          obtain ⟨_, _, _, _, _, rfl⟩ := hok.1 <;> cases ro <;> simp [ObjTy.view, sub] at hview)
      (by rintro n rfl; rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h)
    exact ⟨l, len, rfl, hlen, hf.1, hf.2⟩
  · obtain ⟨len, hlen, hf⟩ := key hd
      (by rintro ⟨fs, rfl⟩; simp [ObjTy.view, sub] at hview)
      (by rintro ⟨F, rfl | ⟨_, rfl⟩⟩ <;> obtain ⟨o, _, hok⟩ := hs.objs l _ hd <;>
          obtain ⟨_, _, _, _, _, rfl⟩ := hok.1 <;> simp [ObjTy.view, sub] at hview)
      (by rintro n rfl; rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h)
    exact ⟨l, len, rfl, hlen, hf.1, hf.2⟩

/-- A record field a typed object view has is found by a lookup: as an own data property, or
absent along the whole chain. -/
theorem ObjOK.record_finds {W : StoreTy} {s : State} {l : Loc} {o : Obj} {ds : List Field}
    (ho : s.obj? l = some o) (hok : ObjOK W s o (.record ds)) {name : String} {k : FieldMode}
    {u : Ty} (hm : ds.lookup name = some (k, u)) :
    ∃ r, FindsProp s (PropertyKey.ofString name) l r ∧
      (r = none ∨ ∃ v w e c, r = some (.data v w e c)) := by
  have hfield := hok.2.2.2 name k u hm
  have hown : o.ownProperty? (PropertyKey.ofString name) = o.props.lookup (PropertyKey.ofString name) := by
    simp [Obj.ownProperty?, hok.1]
  revert hfield
  cases hp : o.props.lookup (PropertyKey.ofString name) with
  | none =>
    intro ⟨_, hu, hlacks⟩
    cases hpr : o.proto with
    | none => exact ⟨none, .root ho (hown.trans hp) hu hpr, .inl rfl⟩
    | some q =>
      rw [hpr] at hlacks
      exact ⟨none, .proto ho (hown.trans hp) hu hpr (hlacks.finds q rfl), .inl rfl⟩
  | some p =>
    cases p with
    | accessor => intro h; exact h.elim
    | data v w e c => intro _; exact ⟨_, .own ho (hown.trans hp), .inr ⟨v, w, e, c, rfl⟩⟩

/-- A field read of a value of an object type finds the field of the object's record. -/
theorem ValueHasType.record_finds {W : StoreTy} {s : State} {σ : List (String × Ty)} {v : Value}
    {m : Ty} {name : String} {mode : FieldMode} {ft : Ty} (hs : StoreOK W s)
    (hv : ValueHasType W v (m.subst σ)) (hf : m.field? name = some (mode, ft)) :
    ∃ loc o r, v = .object loc ∧ s.obj? loc = some o ∧ FindsProp s (PropertyKey.ofString name) loc r ∧
      (r = none ∨ ∃ v' w e c, r = some (.data v' w e c)) := by
  cases m with
  | object fs =>
    rw [Ty.subst_object] at hv
    obtain ⟨loc, d, rfl, hd, hview⟩ := hv
    obtain ⟨o, ho, hok⟩ := hs.objs loc d hd
    have hfs : fs.lookup name = some (mode, ft) := hf
    have hfs' := lookup_map_field σ fs name
    rw [hfs] at hfs'
    cases d with
    | record ds =>
      simp only [ObjTy.view, sub, Bool.or_eq_true, beq_iff_eq] at hview
      have hmem : ∃ k u, ds.lookup name = some (k, u) := by
        rcases hview with heq | hview
        · rw [heq]
          exact ⟨mode, ft.subst σ, by rw [hfs']; rfl⟩
        · have := (fieldsSub_iff ds _).mp hview name mode (ft.subst σ) (lookup_mem (by rw [hfs']; rfl))
          obtain ⟨k, u, hl, _⟩ := (fieldSub_iff ds name mode _).mp this
          exact ⟨k, u, hl⟩
      obtain ⟨k, u, hm⟩ := hmem
      obtain ⟨r, hr, hr'⟩ := hok.record_finds ho hm
      exact ⟨loc, o, r, rfl, ho, hr, hr'⟩
    | array _ | tuple _ => simp [ObjTy.view, sub] at hview
    | function F | builtin _ F =>
      obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
      simp [ObjTy.view, sub] at hview
    | intrinsic _ =>
      rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all
  | _ => simp [Ty.field?] at hf

theorem List.mapM_option_mem {α β : Type} {g : α → Option β} :
    ∀ {ms : List α} {xs : List β}, ms.mapM g = some xs → ∀ m ∈ ms, ∃ y, g m = some y ∧ y ∈ xs
  | [], _, _, m, hm => by simp at hm
  | a :: ms, xs, h, m, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨y, hy, by simp⟩
    · obtain ⟨z, hz, hzs⟩ := List.mapM_option_mem hys m hm
      exact ⟨z, hz, by simp [hzs]⟩

theorem run_propertyValue_data {call : CallFn} {v r : Value} {w e c : Bool} {s : State} :
    run (propertyValue call (some (.data v w e c)) r) s = (.ok v, s) := rfl

theorem run_propertyValue_none {call : CallFn} {r : Value} {s : State} :
    run (propertyValue call none r) s = (.ok .undefined, s) := rfl

theorem lookup_mem_beq {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases p with ⟨a', b'⟩
    simp only [List.lookup_cons] at h
    split at h
    · rename_i he
      cases Option.some.inj h
      have : a = a' := by simpa using he
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem ownProperty_valid {s : State} {l : Loc} {o : Obj} {k : PropertyKey} {p : Property}
    (hc : Logic.CellsWF s) (ho : s.obj? l = some o) (hp : o.ownProperty? k = some p) : p.Valid s := by
  have hprops : ∀ q, o.props.lookup k = some q → q.Valid s := fun q hq =>
    (hc.objs l o ho).props (k, q) (lookup_mem_beq hq)
  unfold Obj.ownProperty? at hp
  split at hp
  · split at hp
    · cases hp; trivial
    · exact hprops p hp
  · split at hp
    · cases hp; trivial
    · split at hp
      · cases hp; trivial
      · exact hprops p hp
  · exact hprops p hp

theorem FindsProp.valid {s : State} {k : PropertyKey} {l : Loc} {v : Value} {w e c : Bool}
    (hc : Logic.CellsWF s) : ∀ {r : Option Property}, FindsProp s k l r → r = some (.data v w e c) →
      v.Valid s := by
  intro r h
  induction h with
  | own ho hp => intro he; cases he; exact ownProperty_valid hc ho hp
  | root => intro he; cases he
  | proto _ _ _ _ _ ih => exact ih

/-- Reading a property of an object type from a value of the type: a value of the property's
type, without a change of state. -/
theorem readField_read {call : CallFn} {σ : List (String × Ty)} {W : StoreTy} {s : State} {v : Value}
    {so τ : Ty} {name : String} (hs : StoreOK W s) (hv : ValueHasType W v (so.subst σ))
    (hm : so.readField name = some τ) :
    ∃ u, run (getMember call v (.string (ofString name))) s = (.ok u, s) ∧ u.Valid s ∧
      ValueHasType W u (τ.subst σ) := by
  unfold Ty.readField at hm
  dsimp only at hm
  split at hm
  · cases hm
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨m, hmem, hvm⟩ := (ValueHasType.subst_members_iff W v σ so).mp hv
  obtain ⟨y, hy, hyxs⟩ := List.mapM_option_mem hxs m hmem
  obtain ⟨⟨mode, ft⟩, hfield, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨loc, o, r, rfl, ho, hr, hr'⟩ := hvm.record_finds hs hfield
  rw [run_getMember_object hs hr]
  have typed (field : Value) (hread : FieldRead s (PropertyKey.ofString name) o field) :
      ValueHasType W field ((Ty.ofMembers xs).subst σ) := by
    have hobs := hs.fieldObservation (v := .object loc) (t := so) (σ := σ) (fun loc' o' he ho' => by
      cases Value.object.inj he; cases Option.some.inj (ho.symm.trans ho'); exact hread)
    exact ValueHasType.subst_ofMembers_iff.mpr ⟨_, hyxs, hobs m hmem hvm mode ft hfield⟩
  rcases hr' with rfl | ⟨v', w, e, c, rfl⟩
  · exact ⟨_, run_propertyValue_none, trivial, typed _ ((hr.fieldRead ho).2 rfl)⟩
  · exact ⟨v', run_propertyValue_data, hr.valid hs.cells rfl, typed _ ((hr.fieldRead ho).1 v' w e c rfl)⟩

theorem intrinsicMembers_ty {n m : String} {b : Option String} {τ : Ty} (h : (m, b, τ) ∈ intrinsicMembers n) :
    (b.isSome ∧ τ = predicateFn) ∨ (b = none ∧ τ = .number) := by
  unfold intrinsicMembers at h
  split at h
  · simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl⟩
  · simp at h

theorem intrinsicMembers_closed {n m : String} {b : Option String} {τ : Ty} (h : (m, b, τ) ∈ intrinsicMembers n) :
    τ.freeVars = [] := by
  rcases intrinsicMembers_ty h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [predicateFn, Ty.freeVars]
/-- The object of a value of an intrinsic object's type. -/
theorem ValueHasType.intrinsic_obj {W : StoreTy} {s : State} {v : Value} {n : String} {c : Option Ty}
    (hs : StoreOK W s) (hv : ValueHasType W v (.intrinsic n c)) :
    ∃ l o, v = .object l ∧ W.objs l = some (.intrinsic n) ∧ s.obj? l = some o ∧ ObjOK W s o (.intrinsic n) := by
  obtain ⟨l, d, rfl, hd, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  cases d with
  | record _ | array _ | tuple _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic n' =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h
    exact ⟨l, o, rfl, hd, ho, hok⟩

/-- Reading a static member of an intrinsic object: an own data property, of the member's type, and
a method's built-in function. -/
theorem ValueHasType.intrinsic_member {call : CallFn} {W : StoreTy} {s : State} {v : Value} {n : String}
    {c : Option Ty} {m : String} {b : Option String} {τ : Ty} (hs : StoreOK W s)
    (hv : ValueHasType W v (.intrinsic n c)) (hm : (intrinsicMembers n).lookup m = some (b, τ)) :
    ∃ l o fv, v = .object l ∧ s.obj? l = some o ∧
      run (getMember call v (.string (ofString m))) s = (.ok fv, s) ∧
      FieldRead s (.ofString m) o fv ∧ fv.Valid s ∧ ValueHasType W fv τ ∧
      ∀ bn, b = some bn → ∃ f, fv = .object f ∧ W.objs f = some (.builtin bn τ) := by
  obtain ⟨l, o, rfl, _, ho, hk, hmem, _⟩ := hv.intrinsic_obj hs
  have hin := lookup_mem_beq hm
  obtain ⟨fv, w, e, cf, hown, _, hval⟩ := hmem m b τ hin
  have hfind : FindsProp s (.string (ofString m)) l (some (.data fv w e cf)) := .own ho hown
  refine ⟨l, o, fv, rfl, ho, by rw [run_getMember_object hs hfind, run_propertyValue_data],
    (hfind.fieldRead ho).1 _ _ _ _ rfl, hfind.valid hs.cells rfl, ?_, ?_⟩
  · cases b with
    | none => exact hval
    | some bn =>
      obtain ⟨f, rfl, hf⟩ := hval
      rcases intrinsicMembers_ty hin with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact ⟨f, _, rfl, hf, sub_refl _⟩
      · cases h
  · intro bn hb
    subst hb
    exact hval

theorem readField_out {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {W : StoreTy} {s : State}
    {env : EnvLoc} {v : Value} {so τ : Ty} {name : String} {Φv : Fl} (hs : StoreOK W s)
    (hv : ValueHasType W v (so.subst σ)) (hm : so.readField name = some τ)
    (hval : EnvMatches W s env Γ σ Φv) :
    Out W s env {} [] (ExprR env Γ σ τ Φv Φv)
      (run (getMember (callFunction k) v (.string (ofString name))) s) := by
  obtain ⟨u, hr, hu, hut⟩ := readField_read (call := callFunction k) hs hv hm
  rw [hr]
  exact ⟨W, Step.refl hs env {} [], hu, hut, by split <;> exact hval⟩

theorem safe_member {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy}
    {s : State} {env : EnvLoc} {P : Expr → Prop} (ih : ExprSafe P k) {o : Expr} {name : String}
    {so τ : Ty} {t f : Fl} (hPo : P o)
    (hd : HasType Γ (some Φ) o so t f) (hm : memberTy so name = some τ)
    (hc : Γ.Covers (Expr.member o name).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.member o name).summary [] (ExprR env Γ σ τ (Fl.val t f) (Fl.val t f))
      (run (evalExpr (k + 1) env (.member o name)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hPo hd hc ht)
    (fun W₁ v s₁ hst ⟨hvv, hv, hf⟩ => ?_) (by simp) (by simp)
  have hs₁ := hst.ok
  have hval := hf.val hs₁
  have arrayLength (hso : (∃ e ro, so = .array e ro) ∨ (∃ ts ro, so = .tuple ts ro))
      (hn : name = "length") (hτ : τ = .nat) :
      Out W₁ s₁ env {} [] (ExprR env Γ σ τ (Fl.val t f) (Fl.val t f))
        (run (getMember (callFunction k) v (.string (ofString name))) s₁) := by
    subst hn hτ
    obtain ⟨loc, len, rfl, hlen, _, hfind⟩ := hv.array_length_finds hs₁ hso
    rw [show ofString "length" = lengthKey from rfl, run_getMember_object hs₁ hfind,
      run_propertyValue_data]
    refine ⟨W₁, Step.refl hs₁ env {} [], .of_val trivial ?_ hval⟩
    rw [Ty.subst_nat]
    exact ⟨_, rfl, Number.isNatValued_ofNat (by omega)⟩
  have stringLength (hstr : ∃ str, v = .string str) (hn : name = "length") (hτ : τ = .number) :
      Out W₁ s₁ env {} [] (ExprR env Γ σ τ (Fl.val t f) (Fl.val t f))
        (run (getMember (callFunction k) v (.string (ofString name))) s₁) := by
    subst hn hτ
    obtain ⟨str, rfl⟩ := hstr
    refine ⟨W₁, Step.refl hs₁ env {} [], .of_val trivial ?_ hval⟩
    · rw [Ty.subst_number]; exact ⟨_, rfl⟩
  cases so with
  | array e ro =>
    simp only [memberTy, Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hm
    exact arrayLength (.inl ⟨e, ro, rfl⟩) hm.1 hm.2.symm
  | tuple ts ro =>
    simp only [memberTy, Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hm
    exact arrayLength (.inr ⟨ts, ro, rfl⟩) hm.1 hm.2.symm
  | string =>
    simp only [memberTy, Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hm
    exact stringLength (by rw [Ty.subst_string] at hv; exact hv) hm.1 hm.2.symm
  | lit l =>
    cases l with
    | str str =>
      simp only [memberTy, Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hm
      exact stringLength (by rw [Ty.subst_lit] at hv; exact ⟨_, hv⟩) hm.1 hm.2.symm
    | _ => exact readField_out hs₁ hv (by simpa [memberTy] using hm) hval
  | intrinsic n c =>
    obtain ⟨⟨b, τ'⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [Ty.subst_intrinsic] at hv
    obtain ⟨l, o, fv, rfl, ho, hrun, _, hfv, hty, _⟩ := hv.intrinsic_member (call := callFunction k) hs₁ hl
    rw [hrun]
    refine ⟨W₁, Step.refl hs₁ env {} [], .of_val hfv ?_ hval⟩
    rw [Ty.subst_closed (intrinsicMembers_closed (lookup_mem_beq hl))]
    exact hty
  | _ => exact readField_out hs₁ hv (by simpa [memberTy] using hm) hval

end JS.Types

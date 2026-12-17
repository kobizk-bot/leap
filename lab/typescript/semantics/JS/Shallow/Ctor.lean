import JS.Shallow.Class

/-!
# Constructors

The constructor of a base class in the realm (`CtorAt`), the object `new` allocates for it with
the class prototype (`run_ordinaryCreateFromConstructor`), and its fields without initializers,
defined as `undefined` (`run_defineFields`). `JS.Shallow.CtorLink` runs the constructor's body.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- The constructor of a base class in the realm: the class constructor closure at `F` with the
instance fields `fields` and the code `code` over the class environment `cenv`, whose `prototype`
property holds the ordinary object `P`. -/
def CtorAt (realm : State) (F P : Loc) (fields : List ClassField) (code : Code) (cenv : EnvLoc) : Prop :=
  ∃ fo c, realm.obj? F = some fo ∧ fo.kind = .closure c ∧ c.kind = .classConstructor .base fields ∧
    c.code = code ∧ c.env = cenv ∧ fo.unmodelled = [] ∧
    fo.ownProperty? (.string (ofString "prototype")) = some (.data (.object P) false false false) ∧
    ∃ po, realm.obj? P = some po ∧ po.kind = .ordinary

section run

variable {s : State} {call : CallFn}

theorem run_ordinaryCreateFromConstructor {F P : Loc} {fo po : Obj} (hF : s.obj? F = some fo)
    (hp : fo.ownProperty? (.string (ofString "prototype")) = some (.data (.object P) false false false))
    (hpo : s.obj? P = some po) (hpk : po.kind = .ordinary) :
    run (ordinaryCreateFromConstructor call (.object F)) s =
      (.ok s.objs.size, { s with objs := s.objs.push { kind := .ordinary, proto := some P } }) := by
  have hg : getPropP s F (.string (ofString "prototype")) = some (.object P) := getPropP_own hF hp
  simp [ordinaryCreateFromConstructor, getPrototypeFromConstructor, run_bind, run_getProp hg, checkPrototype,
    run_getObj hpo, hpk, ordinaryObjectCreate, run_allocObj, intrinsics]

end run

/-- The fields of a class without initializers, by their keys. -/
def plainFields (ks : List PropertyKey) : List ClassField := ks.map fun k => ⟨k, none⟩

theorem run_defineFields {s : State} {k : Nat} {O : Loc} {o : Obj} (ho : s.obj? O = some o) (hk : o.kind = .ordinary)
    (he : o.extensible = true) (hu : o.unmodelled = []) {ks : List PropertyKey}
    (hnone : ∀ x ∈ ks, o.props.lookup x = none) (hnd : ks.Nodup) :
    run (forIn (plainFields ks) PUnit.unit fun field _ => do
        defineField (k + 1) O field
        pure (ForInStep.yield PUnit.unit)) s =
      (.ok PUnit.unit, { s with objs := s.objs.set! O { o with props := o.props ++ ks.map fun x => (x, .data .undefined) } }) := by
  induction ks generalizing s o with
  | nil =>
    have : s.objs.set! O o = s.objs := by
      simp only [Array.set!_eq_setIfInBounds]; exact setIfInBounds_self ho
    simp only [plainFields, List.map_nil, List.forIn_nil, List.append_nil, run_pure]
    rw [this]
  | cons x ks ih =>
    simp only [plainFields, List.map_cons, List.forIn_cons] at ih ⊢
    have h1 := run_createDataProperty_ordinary (call := callFunction k) (v := .undefined) ho hk he hu
      (hnone x (by simp))
    have hnd' := List.nodup_cons.1 hnd
    have ho' : ({ s with objs := s.objs.set! O { o with props := o.props ++ [(x, .data .undefined)] } } : State).obj? O =
        some { o with props := o.props ++ [(x, .data .undefined)] } := by
      simp [State.obj?, lt_of_obj? ho]
    have h2 : run (defineField (k + 1) O ⟨x, none⟩) s =
        (.ok (), { s with objs := s.objs.set! O { o with props := o.props ++ [(x, .data .undefined)] } }) := by
      simp only [defineField, run_bind, run_pure]; exact h1
    simp only [run_bind, h2, run_pure]
    have ih' := ih ho' hk he hu (fun y hy => by
      have hxy : (y == x) = false := beq_false_of_ne fun e => hnd'.1 (e ▸ hy)
      simp [List.lookup_append, hnone y (by simp [hy]), List.lookup, hxy]) hnd'.2
    rw [ih']
    simp [List.append_assoc]

end JS.Shallow

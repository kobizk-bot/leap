import JS.Types.Safety.Callback

/-!
# `split`

`split` of a string at a string, without a `@@split` method on strings, computes the parts
without running code and allocates a dense array of them.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- The outcome of allocating an array of strings from `s`, unchanged before. -/
def AllocStrings (s : State) (o : Except Abort Value × State) : Prop :=
  ∃ l : List Value, (∀ v ∈ l, ∃ str, v = .string str) ∧
    ((l.length ≤ 2^32 - 1 ∧ o = (.ok (.object s.objs.size),
      { s with objs := s.objs.push (Logic.denseArray s.intrinsics.arrayPrototype l) })) ∨
     o = (.error (.limit arrayLimit), s))

section split

variable {W : StoreTy} {s : State}

/-- Allocating an array of strings. -/
theorem run_allocArray_bind {l : List Value} {β : Type} {k : Loc → M β} (P : Except Abort β × State → Prop)
    (hP : ∀ s', l.length ≤ 2^32 - 1 → s' = { s with objs := s.objs.push (Logic.denseArray s.intrinsics.arrayPrototype l) } →
      P (run (k s.objs.size) s'))
    (hlim : P (.error (.limit arrayLimit), s)) :
    P (run (allocArray l >>= k) s) := by
  rw [run_bind]
  by_cases hlen : l.length ≤ 2^32 - 1
  · rw [Logic.run_allocArray hlen]
    exact hP _ hlen rfl
  · have : run (allocArray l) s = (.error (.limit arrayLimit), s) := by
      simp [allocArray, run_throw, show l.length > 4294967295 by omega]
    rw [this]
    exact hlim

/-- A string has no `@@split` method. -/
theorem run_getMethod_string_split (hs : StoreOK W s) (hr : RealmOK W s) {call : CallFn}
    (str : JSString) : run (getMethod call (.string str) (.ofWellKnown .split)) s = (.ok .undefined, s) := by
  have h := hr.stringSymbols
  obtain ⟨so, hso, hsp, _⟩ := hr.stringProto
  obtain ⟨oo, hoo, hop, _⟩ := hr.objectProto
  obtain ⟨hso1, hso2⟩ := (h _ (by simp) so hso).2
  obtain ⟨hoo1, hoo2⟩ := (h _ (by simp) oo hoo).2
  have hfind : FindsProp s (.ofWellKnown .split) s.intrinsics.stringPrototype none :=
    .proto hso hso1 hso2 hsp (.root hoo hoo1 hoo2 hop)
  have hprim : primitiveOwnProperty? (.string str) (.ofWellKnown .split) = none := rfl
  simp only [getMethod, getV, getPropOf, findPrimitiveProperty?, primitivePrototype, hprim, run_bind,
    JS.intrinsics, Logic.run_get, run_pure]
  rw [run_findProperty hs hfind]
  rfl

/-- Allocating an array of strings and returning it. -/
theorem allocStrings_pure {l : List Value} (hl : ∀ v ∈ l, ∃ str, v = .string str) :
    AllocStrings s (run (do let r ← allocArray l; pure (Value.object r)) s) :=
  run_allocArray_bind (AllocStrings s) (fun _ hlen h => ⟨l, hl, .inl ⟨hlen, by rw [h]; rfl⟩⟩) ⟨l, hl, .inr rfl⟩

theorem run_split (hs : StoreOK W s) (hr : RealmOK W s) {call : CallFn} {x a : JSString} {args : List Value}
    (ha : arg args 0 = .string a) (hb : ValueHasType W (arg args 1) optNumber) :
    AllocStrings s (run (Builtins.String.split call (.string x) args) s) := by
  have hx : (Value.string x == Value.undefined || Value.string x == Value.null) = false := rfl
  simp only [Builtins.String.split, ha, hx, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, run_getMethod_string_split hs hr]
  simp only [↓reduceIte, toJSString, primitiveToString, pure_bind]
  split
  all_goals first
    | (obtain ⟨n, hn⟩ := run_toNumber_opt (s := s) (call := call) hb; rw [run_bind, hn]; dsimp only
       generalize n.toUint32Nat = lim)
    | generalize (4294967295 : Nat) = lim
  all_goals
    split
    · exact allocStrings_pure (by simp)
    split
    · rename_i h; exact absurd h (by intro h'; cases h')
    split
    · exact allocStrings_pure fun v hv => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact ⟨_, rfl⟩
    refine forIn_range_bind (Q := AllocStrings s) (I := fun _ acc s' => s' = s ∧ acc.1 = none ∧
      ∀ v ∈ acc.2.1, ∃ str, v = Value.string str) ?_ ?_ ⟨rfl, rfl, by simp⟩
    · rintro i ⟨r₁, r₂, r₃⟩ s' _ ⟨rfl, hr₁, hstr⟩
      simp only at hr₁ hstr ⊢
      subst hr₁
      have hstr' : ∀ y, ∀ v ∈ r₂ ++ [Value.string y], ∃ str, v = Value.string str := fun y v hv => by
        rcases List.mem_append.mp hv with hv | hv
        · exact hstr v hv
        · simp at hv; exact ⟨_, hv⟩
      by_cases hc : (decide (i ≥ r₃) && Builtins.String.matchesAt x a i) = true
      · simp only [hc, ↓reduceIte]
        have hL := hstr' { units := List.take (i - r₃) (List.drop r₃ x.units) }
        generalize r₂ ++ [Value.string { units := List.take (i - r₃) (List.drop r₃ x.units) }] = L at hL ⊢
        by_cases hl : L.length = lim
        · simp only [hl, ↓reduceIte, run_bind]
          by_cases hlen : L.length ≤ 2^32 - 1
          · rw [Logic.run_allocArray hlen]
            exact ⟨L, hL, .inl ⟨hlen, rfl⟩⟩
          · have : run (allocArray L) s' = (.error (.limit arrayLimit), s') := by
              simp [allocArray, run_throw, show L.length > 4294967295 by omega]
            rw [this]
            exact ⟨L, hL, .inr rfl⟩
        · simp only [hl, ↓reduceIte, run_pure]
          exact ⟨trivial, trivial, hL⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, run_pure]
        exact ⟨trivial, trivial, hstr⟩
    · rintro ⟨r₁, r₂, r₃⟩ s' ⟨rfl, hr₁, hstr⟩
      simp only at hr₁ hstr ⊢
      subst hr₁
      exact allocStrings_pure fun v hv => by
        rcases List.mem_append.mp hv with hv | hv
        · exact hstr v hv
        · simp at hv; exact ⟨_, hv⟩

set_option maxRecDepth 100000 in
theorem findBuiltin_split :
    findBuiltin "String.prototype.split" =
      some { name := "String.prototype.split", call := fun _ => Builtins.String.split } := rfl

/-- `split` of a string at a string. -/
theorem builtinOK_split :
    BuiltinOK "String.prototype.split" (.fn [] .string [.string, optNumber] none (.array .string false)) := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs hr ho hk hthis _ hargs _
  simp only [Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [Ty.subst_nil, Option.map_none, List.map_id'] at hthis hargs ⊢
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
  show CallOutcome W s (.array .string false) (run (callFunction (k + 1) (.object l) thisV args) s) ∧
    KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
  rw [run_callFunction_builtin ho hk findBuiltin_split]
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨⟨a, ha⟩, hb⟩ := args_two hargs
  obtain ⟨vals, hvals, ⟨hlen, he⟩ | he⟩ := run_split (call := callFunction k) hs hr ha hb
  · rw [he]
    have hpt : ∀ v ∈ vals, ValueHasType W v .string ∧ v.Valid s := fun v hv => by
      obtain ⟨str, rfl⟩ := hvals v hv
      exact ⟨⟨_, rfl⟩, trivial⟩
    have hcells := cells_dense hs hr hlen fun v hv => (hpt v hv).2
    have hok : ObjOK (W.withObj s.objs.size (.array .string))
        { s with objs := s.objs.push (Logic.denseArray s.intrinsics.arrayPrototype vals) }
        (Logic.denseArray s.intrinsics.arrayPrototype vals) (.array .string) :=
      ObjOK.dense_array hlen fun v hv => ValueHasType.mono (StoreTy.withObj_ext hs.objs_none) _ (hpt v hv).1
    have hstep : Step W s _ _ s.globalEnv {} [] :=
      Step.alloc_storage hs hcells (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h) rfl hok
    refine ⟨CallOutcome.of_step hstep rfl ⟨_, .array .string, rfl, by simp [StoreTy.withObj], sub_refl _⟩
      (by simp [Value.Valid]), ?_⟩
    exact ClosuresFrom.push s _ (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h)
  · rw [he]
    exact ⟨trivial, KeepsClosures.self⟩

end split

end JS.Types

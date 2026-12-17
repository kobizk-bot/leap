import JS.Types.Safety.Push

/-!
# The contracts of the string methods

Every string method the library types admit (`stringMethod`) satisfies its contract against its
implementation: on a string receiver with arguments of its parameter types it runs no code and
changes nothing, returning a primitive of its result type, or it throws a native error or exhausts
its resources. `replace` and `replaceAll` of a string by a string find no `@@replace` method on
the string's prototypes (`RealmOK.stringSymbols`).
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)

/-- The outcome of a built-in that runs no code, from the state it starts in: a valid value of
its result type, an exhaustion of resources, or a native error. -/
inductive PureOutcome (W : StoreTy) (s : State) (res : Ty) : Except Abort Value × State → Prop
  | ok {v : Value} : ValueHasType W v res → v.Valid s → PureOutcome W s res (.ok v, s)
  | outOfFuel : PureOutcome W s res (.error .outOfFuel, s)
  | throw (kind : ErrorKind) : PureOutcome W s res
      (.error (.throw (.object s.objs.size)), { s with objs := s.objs.push (errorObj s.intrinsics kind) })

theorem PureOutcome.callOutcome {W : StoreTy} {s : State} {res : Ty} {o : Except Abort Value × State}
    (hs : StoreOK W s) (hr : RealmOK W s) (h : PureOutcome W s res o) :
    CallOutcome W s res o ∧ KeepsClosures s o := by
  cases h with
  | ok hv hvv => exact CallOutcome.unchanged hs hv hvv
  | outOfFuel => exact ⟨trivial, KeepsClosures.self⟩
  | throw kind =>
    rw [← run_throwError (α := Value) kind ""]
    have henv : ∃ e, s.env? s.globalEnv = some e := by
      obtain ⟨_, e, he, _⟩ := hs.envs _ _ hr.globalTy
      exact ⟨e, he⟩
    exact push_throwError hs henv (Step.refl hs _ {} []) rfl hr (fun _ o _ h hk => ⟨o, h, hk⟩) kind ""

/-- A built-in function that, on a receiver and arguments of its parameter types, runs no code and
changes nothing, returning a primitive of its result type or failing without effects, satisfies its
contract. -/
theorem builtinOK_outcome {name : String} {recv res : Ty} {ps : List Ty} {rest : Option Ty}
    {f : CallFn → Value → List Value → M Value}
    (hb : findBuiltin name = some { name := name, call := fun _ => f })
    (hrun : ∀ (W : StoreTy) (s : State) (call : CallFn) (thisV : Value) (args : List Value), StoreOK W s →
      RealmOK W s → ValueHasType W thisV recv → ArgsHaveTypes W args ps rest →
      PureOutcome W s res (run (f call thisV args) s)) :
    BuiltinOK name (.fn [] recv ps rest res) := by
  intro tps recv' ps' rest' res' σ hF hσ W s k l o thisV args hs hr ho hk hthis _ hargs _
  simp only [Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [Ty.subst_nil, List.map_id'] at hthis hargs ⊢
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s res (run (callFunction (k + 1) (.object l) thisV args) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
    rw [run_callFunction_builtin ho hk hb]
    refine (hrun W s (callFunction k) thisV args hs hr hthis ?_).callOutcome hs hr
    cases rest <;> simpa using hargs

section strings
variable {W : StoreTy} {s : State}

set_option maxRecDepth 100000 in
theorem findBuiltin_trim {m : String} {a b : Bool}
    (h : (m, a, b) ∈ [("trim", true, true), ("trimStart", true, false), ("trimEnd", false, true)]) :
    findBuiltin ("String.prototype." ++ m) =
      some { name := "String.prototype." ++ m, call := fun _ => Builtins.String.trim a b } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

theorem builtinOK_trim {m : String} {a b : Bool}
    (h : (m, a, b) ∈ [("trim", true, true), ("trimStart", true, false), ("trimEnd", false, true)]) :
    BuiltinOK ("String.prototype." ++ m) (.fn [] .string [] none .string) := by
  refine builtinOK_outcome (findBuiltin_trim h) fun W s call thisV args _ _ hthis _ => ?_
  obtain ⟨x, rfl⟩ := hthis
  simp only [Builtins.String.trim, run_bind, run_receiver_string]
  exact .ok ⟨_, rfl⟩ trivial

theorem run_toJSString_optString {call : CallFn} {v : Value} (hv : ValueHasType W v optString) :
    ∃ str, run (toJSString call v) s = (.ok str, s) := by
  simp only [optString, ValueHasType, AnyHasType] at hv
  rcases hv with ⟨str, rfl⟩ | rfl | h
  · exact ⟨str, rfl⟩
  · exact ⟨_, rfl⟩
  · exact h.elim

set_option maxRecDepth 100000 in
theorem findBuiltin_pad (start : Bool) :
    findBuiltin ("String.prototype." ++ if start then "padStart" else "padEnd") =
      some { name := "String.prototype." ++ if start then "padStart" else "padEnd",
             call := fun _ => Builtins.String.pad start } := by
  cases start <;> rfl

theorem builtinOK_pad (start : Bool) :
    BuiltinOK ("String.prototype." ++ if start then "padStart" else "padEnd")
      (.fn [] .string [.number, optString] none .string) := by
  refine builtinOK_outcome (findBuiltin_pad start) fun W s call thisV args _ _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨⟨n, hn⟩, hb⟩ := args_two hargs
  obtain ⟨str, hstr⟩ := run_toJSString_optString (s := s) (call := call) hb
  simp only [Builtins.String.pad, run_bind, run_receiver_string, hn]
  simp only [toNumber, run_pure]
  repeat' (first | split | simp only [run_bind, run_pure, run_throw, hstr])
  all_goals first
    | exact .ok ⟨_, rfl⟩ trivial
    | exact .outOfFuel

set_option maxRecDepth 100000 in
theorem findBuiltin_repeat :
    findBuiltin "String.prototype.repeat" =
      some { name := "String.prototype.repeat", call := fun _ => Builtins.String.stringRepeat } := rfl

theorem builtinOK_repeat :
    BuiltinOK "String.prototype.repeat" (.fn [] .string [.number] none .string) := by
  refine builtinOK_outcome findBuiltin_repeat fun W s call thisV args _ _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨n, hn⟩ := args_one hargs
  simp only [Builtins.String.stringRepeat, run_bind, run_receiver_string, hn, toNumber, run_pure]
  repeat' (first | split | simp only [run_bind, run_pure, run_throw, run_throwError])
  all_goals first
    | exact .ok ⟨_, rfl⟩ trivial
    | exact .outOfFuel
    | exact .throw _

set_option maxRecDepth 100000 in
theorem findBuiltin_character {m : String} (h : m ∈ ["charAt", "charCodeAt", "codePointAt", "at"]) :
    findBuiltin ("String.prototype." ++ m) =
      some { name := "String.prototype." ++ m, call := fun _ => Builtins.String.character m } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- `charAt`, `charCodeAt`, `codePointAt` and `at` of strings. -/
theorem builtinOK_character {m : String} {res : Ty}
    (h : (m, res) ∈ [("charAt", Ty.string), ("charCodeAt", .number), ("codePointAt", optNumber), ("at", optString)]) :
    BuiltinOK ("String.prototype." ++ m) (.fn [] .string [optNumber] none res) := by
  have hm : m ∈ ["charAt", "charCodeAt", "codePointAt", "at"] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  refine builtinOK_outcome (findBuiltin_character hm) fun W s call thisV args _ _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨n₀, h₀⟩ := run_toNumber_opt (s := s) (call := call) (args_one hargs)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  simp only [Builtins.String.character, run_bind, run_receiver_string, h₀]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    repeat' (first | split | simp only [run_pure])
  all_goals first
    | exact .ok ⟨_, rfl⟩ trivial
    | exact .ok (.inl ⟨_, rfl⟩) trivial
    | exact .ok (.inr (.inl rfl)) trivial
    | simp_all

theorem run_forIn_strings {call : CallFn} :
    ∀ {args : List Value} {acc : JSString}, (∀ v ∈ args, ∃ str, v = .string str) →
    ∃ r, run (forIn (m := M) args acc fun v (r : JSString) => do
        pure (ForInStep.yield (r ++ (← toJSString call v)))) s = (.ok r, s)
  | [], acc, _ => ⟨acc, rfl⟩
  | v :: vs, acc, h => by
    obtain ⟨str, rfl⟩ := h v (by simp)
    rw [List.forIn_cons, run_bind]
    have hb : run (do pure (ForInStep.yield (acc ++ (← toJSString call (.string str)))) : M _) s =
        (.ok (.yield (acc ++ str)), s) := rfl
    rw [hb]
    exact run_forIn_strings (fun w hw => h w (by simp [hw]))

theorem ArgsHaveTypes.all_string :
    ∀ {args : List Value}, ArgsHaveTypes W args [] (some .string) → ∀ v ∈ args, ∃ str, v = .string str
  | [], _, _, hv => by simp at hv
  | v :: vs, ⟨hv, hrest⟩, w, hw => by
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hv
    · exact ArgsHaveTypes.all_string hrest w hw

set_option maxRecDepth 100000 in
theorem findBuiltin_concat :
    findBuiltin "String.prototype.concat" =
      some { name := "String.prototype.concat", call := fun _ => Builtins.String.concat } := rfl

/-- `concat` of strings with strings. -/
theorem builtinOK_concat :
    BuiltinOK "String.prototype.concat" (.fn [] .string [] (some .string) .string) := by
  refine builtinOK_outcome findBuiltin_concat fun W s call thisV args _ _ hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨r, hr⟩ := run_forIn_strings (call := call) (s := s) (acc := x) hargs.all_string
  simp only [Builtins.String.concat, run_bind, run_receiver_string]
  rw [hr]
  exact .ok ⟨_, rfl⟩ trivial

/-- A string has no `@@replace` method. -/
theorem run_getMethod_string_replace (hs : StoreOK W s) (hr : RealmOK W s) {call : CallFn}
    (str : JSString) : run (getMethod call (.string str) (.ofWellKnown .replace)) s = (.ok .undefined, s) := by
  have h := hr.stringSymbols
  obtain ⟨so, hso, hsp, _⟩ := hr.stringProto
  obtain ⟨oo, hoo, hop, _⟩ := hr.objectProto
  obtain ⟨hso1, hso2⟩ := (h _ (by simp) so hso).1
  obtain ⟨hoo1, hoo2⟩ := (h _ (by simp) oo hoo).1
  have hfind : FindsProp s (.ofWellKnown .replace) s.intrinsics.stringPrototype none :=
    .proto hso hso1 hso2 hsp (.root hoo hoo1 hoo2 hop)
  have hprim : primitiveOwnProperty? (.string str) (.ofWellKnown .replace) = none := rfl
  simp only [getMethod, getV, getPropOf, findPrimitiveProperty?, primitivePrototype, hprim, run_bind,
    JS.intrinsics, Logic.run_get, run_pure]
  rw [run_findProperty hs hfind]
  rfl

/-- A computation that runs no code, changes nothing and gives a value satisfying `P`. -/
def Yields {α : Type} (s : State) (m : M α) (P : α → Prop) : Prop := ∃ r, run m s = (.ok r, s) ∧ P r

theorem Yields.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Yields s (pure a : M α) P := ⟨a, rfl, h⟩

theorem Yields.bind {α β : Type} {m : M α} {f : α → M β} {Q : α → Prop} {P : β → Prop}
    (h : Yields s m Q) (hf : ∀ a, Q a → Yields s (f a) P) : Yields s (m >>= f) P := by
  obtain ⟨a, ha, hq⟩ := h
  obtain ⟨b, hb, hp⟩ := hf a hq
  exact ⟨b, by rw [run_bind, ha]; exact hb, hp⟩

theorem Yields.bind_eq {α β : Type} {m : M α} {f : α → M β} {P : β → Prop} {a : α}
    (h : run m s = (.ok a, s)) (hf : Yields s (f a) P) : Yields s (m >>= f) P := by
  obtain ⟨b, hb, hp⟩ := hf
  exact ⟨b, by rw [run_bind, h]; exact hb, hp⟩

theorem Yields.ite {α : Type} {c : Prop} [Decidable c] {a b : M α} {P : α → Prop} (ha : c → Yields s a P)
    (hb : ¬c → Yields s b P) : Yields s (if c then a else b) P := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem Yields.forInList {α β : Type} {f : α → β → M (ForInStep β)}
    (h : ∀ x acc, Yields s (f x acc) fun _ => True) (xs : List α) (init : β) :
    Yields s (forIn xs init f) fun _ => True := by
  obtain ⟨r, hr, -⟩ := run_forIn_inv (s := s) (fun _ => True) f
    (fun x acc _ => h x acc) xs init trivial
  exact ⟨r, hr, trivial⟩

theorem Yields.arrayForIn {α β : Type} {f : α → β → M (ForInStep β)}
    (h : ∀ x acc, Yields s (f x acc) fun _ => True) (xs : Array α) (init : β) :
    Yields s (ForIn.forIn xs init f) fun _ => True := by
  rw [← Array.forIn_toList]
  exact Yields.forInList h xs.toList init

/-- The steps of a computation that runs no code: values, conditions, loops whose bodies run no
code, and computations of known results. -/
macro "yields" : tactic => `(tactic| repeat' (first
  | contradiction
  | ((with_reducible apply Yields.pure); (first | exact ⟨_, rfl⟩ | trivial))
  | (with_reducible apply Yields.ite) <;> intro _
  | (refine Yields.bind (Yields.forInList (fun _ _ => ?_) _ _) fun _ _ => ?_)
  | ((with_reducible apply Yields.bind_eq); rfl)
  | split))

/-- `GetSubstitution` without captures runs no code. -/
theorem yields_getSubstitution {call : CallFn} (m str : JSString) (p : Nat) (t : JSString) :
    Yields s (Builtins.RegExp.getSubstitution call m str p [] .undefined t) fun _ => True := by
  unfold Builtins.RegExp.getSubstitution
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', pure_bind]
  yields

theorem run_requireGlobal_string {call : CallFn} (a : JSString) :
    run (Builtins.String.requireGlobal call (.string a)) s = (.ok (), s) := rfl

theorem run_symbolMethod_string (hs : StoreOK W s) (hr : RealmOK W s) {call : CallFn}
    (str : JSString) : run (Builtins.String.symbolMethod call (.string str) .replace) s = (.ok none, s) := by
  simp only [Builtins.String.symbolMethod, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, run_getMethod_string_replace hs hr]
  rfl

theorem run_replace_strings (hs : StoreOK W s) (hr : RealmOK W s) (all : Bool) {call : CallFn} (x : JSString)
    {args : List Value} {a b : JSString} (ha : arg args 0 = .string a) (hb : arg args 1 = .string b) :
    ∃ r, run (Builtins.String.replace all call (.string x) args) s = (.ok (.string r), s) := by
  suffices h : Yields s (Builtins.String.replace all call (.string x) args) fun v => ∃ r, v = .string r by
    obtain ⟨_, hr, r, rfl⟩ := h
    exact ⟨r, hr⟩
  simp only [Builtins.String.replace, ha, hb, Std.Legacy.Range.forIn_eq_forIn_range', pure_bind]
  repeat' (first
    | (with_reducible apply Yields.bind_eq (run_symbolMethod_string hs hr _))
    | (refine Yields.bind (yields_getSubstitution _ _ _ _) fun _ _ => ?_)
    | contradiction
    | ((with_reducible apply Yields.pure); (first | exact ⟨_, rfl⟩ | trivial))
    | (with_reducible apply Yields.ite) <;> intro _
    | (refine Yields.bind (Yields.forInList (fun _ _ => ?_) _ _) fun _ _ => ?_)
    | (refine Yields.bind (Yields.arrayForIn (fun _ _ => ?_) _ _) fun _ _ => ?_)
    | ((with_reducible apply Yields.bind_eq); rfl)
    | split)


set_option maxRecDepth 100000 in
theorem findBuiltin_replace (all : Bool) :
    findBuiltin ("String.prototype." ++ if all then "replaceAll" else "replace") =
      some { name := "String.prototype." ++ if all then "replaceAll" else "replace",
             call := fun _ => Builtins.String.replace all } := by
  cases all <;> rfl

/-- `replace` and `replaceAll` of strings by strings. -/
theorem builtinOK_replace (all : Bool) :
    BuiltinOK ("String.prototype." ++ if all then "replaceAll" else "replace")
      (.fn [] .string [.string, .string] none .string) := by
  refine builtinOK_outcome (findBuiltin_replace all) fun W s call thisV args hs hr hthis hargs => ?_
  obtain ⟨x, rfl⟩ := hthis
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := args_two hargs
  obtain ⟨r, hrun⟩ := run_replace_strings hs hr all x ha hb
  rw [hrun]
  exact .ok ⟨_, rfl⟩ trivial

/-- Every string method the library admits satisfies its contract, given that `split` does. -/
theorem builtinOK_stringMethod
    (hsplit : BuiltinOK "String.prototype.split" (.fn [] .string [.string, optNumber] none (.array .string false)))
    {m : String} {F : Ty} (h : stringMethod m = some F) : BuiltinOK ("String.prototype." ++ m) F := by
  have hm := stringMethod_name h
  simp only [stringMethodNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stringMethod, Option.some.injEq] at h <;> subst h
  · exact builtinOK_stringSection true
  · exact builtinOK_stringSection false
  · exact builtinOK_character (by simp)
  · exact builtinOK_search (by simp) (by simp)
  · exact builtinOK_search (by simp) (by simp)
  · exact builtinOK_search (by simp) (by simp)
  · exact builtinOK_search (by simp) (by simp)
  · exact builtinOK_search (by simp) (by simp)
  · exact builtinOK_character (by simp)
  · exact builtinOK_character (by simp)
  · exact builtinOK_character (by simp)
  · exact builtinOK_trim (a := true) (b := true) (by simp)
  · exact builtinOK_trim (a := true) (b := false) (by simp)
  · exact builtinOK_trim (a := false) (b := true) (by simp)
  · exact builtinOK_pad true
  · exact builtinOK_pad false
  · exact builtinOK_repeat
  · exact builtinOK_concat
  · exact builtinOK_replace false
  · exact builtinOK_replace true
  · exact hsplit

end strings
end JS.Types

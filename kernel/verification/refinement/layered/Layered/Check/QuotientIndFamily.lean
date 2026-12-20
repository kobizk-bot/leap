import Layered.Check.Replays
import Layered.Check.QuotientReplayFrame

/-! # The constructor family of an accepted quotient induction signature -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.EndStatement (termCell)
set_option autoImplicit false

namespace Layered.Check

private theorem whnf_eq_of_stuck {W : World} {Δ : Ctx} {x y : CVal}
    (stuck : ∀ v, ¬ Derives W Δ (.step x v))
    (run : Derives W Δ (.whnf x y)) : y = x := by
  cases run with
  | whnfRefl => rfl
  | whnfStep step _ => exact (stuck _ step).elim

private theorem whnf_sort_eq {W : World} {Δ : Ctx} {u : Lvl} {y : CVal}
    (run : Derives W Δ (.whnf (.sort u) y)) : y = .sort u :=
  whnf_eq_of_stuck (fun _ step => by cases step) run

private theorem isProp_sort_false {W : World} {Δ : Ctx} {u : Lvl}
    (test : Derives W Δ (.isProp (.sort u) true)) : False := by
  cases test with
  | propPi hw pi _ _ _ _ _ =>
    rw [whnf_sort_eq hw] at pi
    exact pi.elim
  | propYes hw _ _ _ => cases whnf_sort_eq hw

private theorem quotient_type_stuck {W : World} {Δ : Ctx} {n : U32}
    {us : List Lvl} {args : List CVal} {out : CVal} {row : DeclInfo}
    (hrow : W.decl n = some row) (hkind : row.kind = .Quot "type")
    (step : Derives W Δ (.step (.neutral (.const n us .Opaque) args) out)) : False := by
  cases step with
  | stepQuot _ => simp_all
  | stepSucc _ _ hd hk _ _ =>
    rw [hrow] at hd; cases hd; rw [hkind] at hk; cases hk

private def QuotientNeutralType (W : World) (Δ : Ctx) (x : CVal) (key : U32) : Prop :=
  ∃ ls args row, x = .neutral (.const key ls .Opaque) args ∧
    W.decl key = some row ∧ row.kind = .Quot "type" ∧
    (∀ τ, Derives W Δ (.vtype .io x τ) → ∃ u, τ = .sort u)

private theorem QuotientNeutralType.stuck {W : World} {Δ : Ctx} {x : CVal} {key : U32}
    (value : QuotientNeutralType W Δ x key) (out : CVal) :
    ¬ Derives W Δ (.step x out) := by
  obtain ⟨_, _, _, rfl, hrow, hkind, _⟩ := value
  exact quotient_type_stuck hrow hkind

private theorem QuotientNeutralType.name_injective {W : World} {Δ : Ctx} {x : CVal} {a b : U32}
    (left : QuotientNeutralType W Δ x a) (right : QuotientNeutralType W Δ x b) : a = b := by
  obtain ⟨_, _, _, actual, _⟩ := left
  obtain ⟨_, _, _, expected, _⟩ := right
  exact (CHead.const.inj ((CVal.neutral.inj (actual.symm.trans expected)).1)).1

private def QuotientHeadsPreserved (W : World) (Δ : Ctx) (f : Form) : Prop :=
  match f with
  | .conv x y | .cong x y | .congBody x y =>
    ∀ a b, QuotientNeutralType W Δ x a → QuotientNeutralType W Δ y b → a = b
  | _ => True

private theorem split_direction {d : Bool} {P : Prop} (yes : d = true → P) (no : d = false → P) : P := by
  cases d
  · exact no rfl
  · exact yes rfl

private theorem quotient_neutral_heads_preserved {W : World} {Δ : Ctx} {f : Form}
    (h : Derives W Δ f) : QuotientHeadsPreserved W Δ f := by
  induction h
  all_goals try exact True.intro
  case convRefl => exact fun _ _ left right => left.name_injective right
  case convCong _ ih => exact ih
  case convStepL step _ _ _ _ _ =>
    intro _ _ left _
    exact (left.stuck _ step).elim
  case convStepR step _ _ _ _ _ =>
    intro _ _ _ right
    exact (right.stuck _ step).elim
  case convWhnfL head _ _ _ l r =>
    intro a b left right
    cases whnf_eq_of_stuck left.stuck head
    exact split_direction (fun h => l h a b left right) (fun h => (r h b a right left).symm)
  case convWhnfR head _ _ _ l r =>
    intro a b left right
    cases whnf_eq_of_stuck right.stuck head
    exact split_direction (fun h => l h a b left right) (fun h => (r h b a right left).symm)
  case convProof _ _ typed proof _ _ _ _ _ _ _ _ =>
    intro _ _ left _
    obtain ⟨_, _, _, _, _, _, ty⟩ := left
    obtain ⟨u, rfl⟩ := ty _ typed
    exact (isProp_sort_false proof).elim
  case convUnit _ _ typed reduced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ left _
    obtain ⟨_, _, _, _, _, _, ty⟩ := left
    obtain ⟨_, rfl⟩ := ty _ typed
    cases whnf_sort_eq reduced
  case convNeutral same _ _ =>
    intro _ _ left right
    obtain ⟨_, _, _, eqL, _⟩ := left
    obtain ⟨_, _, _, eqR, _⟩ := right
    rw [(CVal.neutral.inj eqL).1, (CVal.neutral.inj eqR).1] at same
    exact same.1
  case congNeutral same _ _ =>
    intro _ _ left right
    obtain ⟨_, _, _, eqL, _⟩ := left
    obtain ⟨_, _, _, eqR, _⟩ := right
    rw [(CVal.neutral.inj eqL).1, (CVal.neutral.inj eqR).1] at same
    exact same.1
  case congBodyNeutral same _ _ =>
    intro _ _ left right
    obtain ⟨_, _, _, eqL, _⟩ := left
    obtain ⟨_, _, _, eqR, _⟩ := right
    rw [(CVal.neutral.inj eqL).1, (CVal.neutral.inj eqR).1] at same
    exact same.1
  case congRefl => exact fun _ _ left right => left.name_injective right
  case congBodyRefl => exact fun _ _ left right => left.name_injective right
  case congOfBody _ ih => exact ih
  case congConv _ _ l r =>
    intro a b left right
    exact split_direction (fun h => l h a b left right) (fun h => (r h b a right left).symm)
  case convStructEta eta _ =>
    intro _ _ _ right
    obtain ⟨_, _, _, eqR, _⟩ := right
    rw [eqR] at eta
    cases eta
  case convStructEtaR eta _ =>
    intro _ _ left _
    obtain ⟨_, _, _, eqL, _⟩ := left
    rw [eqL] at eta
    cases eta
  all_goals
    intro a b left right
    obtain ⟨_, _, _, eqL, _, _, _⟩ := left
    obtain ⟨_, _, _, eqR, _, _, _⟩ := right
    first
    | solve | cases eqL
    | solve | cases eqR
    | simp_all [SameClosure, IsPi, NatZeroV, NatPredV]

private theorem read_pi {W : World} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {e : U32} {A B : RawTerm}
    (type : RawTermDenotes nodes e (.pi A B)) :
    ∃ a b, W.node e = some (.Pi a b) ∧ RawTermDenotes nodes a A ∧ RawTermDenotes nodes b B := by
  cases type with
  | pi node dom cod => exact ⟨_, _, agrees _ _ node, dom, cod⟩

private theorem raw_eval_pi {W : World} {Δ : Ctx} {σ : CEnv} {key : U32}
    {A B : RawTerm} {value : CVal}
    {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    (raw : RawTermDenotes nodes key (.pi A B))
    (eval : Derives W Δ (.eval σ key value)) :
    ∃ d b captured, value = .pi d captured b ∧
      RawTermDenotes nodes d A ∧
      RawTermDenotes nodes b B := by
  obtain ⟨d, b, node, dom, cod⟩ := read_pi agrees raw
  cases eval
  case pi kept read agreement =>
    rw [node] at read
    obtain ⟨rfl, rfl⟩ := expr_ast.Node.Pi.inj (Option.some.inj read)
    exact ⟨_, _, _, rfl, dom, cod⟩
  all_goals simp_all

private theorem raw_eval_sort {W : World} {Δ : Ctx} {σ : CEnv} {key u : U32} {value : CVal}
    {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    (raw : RawTermDenotes nodes key (.sort u))
    (eval : Derives W Δ (.eval σ key value)) : ∃ v, value = .sort v := by
  cases raw with
  | sort cell =>
    have node := agrees _ _ cell
    cases eval
    case sort _ _ result => exact ⟨_, result⟩
    all_goals simp_all

private theorem raw_pi_inst {W : World} {Δ : Ctx} {σ : CEnv} {key : U32}
    {A B : RawTerm} {value P a result : CVal}
    {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    (raw : RawTermDenotes nodes key (.pi A B))
    (eval : Derives W Δ (.eval σ key value))
    (head : Derives W Δ (.whnf value P))
    (instantiate : Derives W Δ (.inst P a result)) :
    ∃ body env, RawTermDenotes nodes body B ∧
      Derives W Δ (.eval env body result) := by
  obtain ⟨d, b, captured, rfl, _, cod⟩ := raw_eval_pi agrees raw eval
  have same := whnf_eq_of_stuck (fun _ step => by cases step) head
  subst P
  cases instantiate with
  | instPi child => exact ⟨_, _, cod, child⟩

private theorem spine_head_inst {W : World} {Δ : Ctx} {g : Grade} {c T a result : CVal}
    {args : List CVal} (run : Derives W Δ (.spine g c T (a :: args) result)) :
    ∃ P next, Derives W Δ (.whnf T P) ∧ Derives W Δ (.inst P a next) ∧
      Derives W Δ (.spine g (c.snocApp a) next args result) := by
  cases run with
  | spineAppIO head _ instantiate tail => exact ⟨_, _, head, instantiate, tail⟩
  | spineAppFull head _ _ _ _ _ instantiate tail => exact ⟨_, _, head, instantiate, tail⟩

private theorem raw_quot_type_spine {W : World} {Δ : Ctx} {g : Grade} {key : U32}
    {levels : List Lvl} {family : DeclInfo} {A B : RawTerm} {u : U32}
    {c : nbe.Class} {a b result : CVal}
    {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    (row : W.decl key = some family)
    (raw : RawTermDenotes nodes family.ty (.pi A (.pi B (.sort u))))
    (run : Derives W Δ (.vtype g (.neutral (.const key levels c) [a, b]) result)) :
    ∃ v, result = .sort v := by
  generalize equation : Form.vtype g (.neutral (.const key levels c) [a, b]) result = f at run
  induction run generalizing g c a b
  case vNeutral typed spine _ _ =>
    cases equation
    cases typed with
    | headConst actual _ _ typ =>
      cases Option.some.inj (row.symm.trans actual)
      cases typ with
      | constType actual _ _ eval =>
        cases Option.some.inj (row.symm.trans actual)
        obtain ⟨head, first, atHead, inst, tail⟩ := spine_head_inst spine
        obtain ⟨_, _, body, evalBody⟩ := raw_pi_inst agrees raw eval atHead inst
        obtain ⟨head, second, atHead, inst, tail⟩ := spine_head_inst tail
        obtain ⟨_, _, sort, evalSort⟩ := raw_pi_inst agrees body evalBody atHead inst
        cases tail
        exact raw_eval_sort agrees sort evalSort
  case vtypeVariant variant _ ih =>
    cases equation
    cases variant with
    | neutral head args =>
      cases head with
      | const _ _ =>
        cases args with
        | cons _ rest =>
          cases rest with
          | cons _ tail =>
            cases tail
            exact ih rfl
  case vtypeIOOfFull _ ih =>
    cases equation
    exact ih rfl
  all_goals cases equation
  simp_all [IsPi]

private inductive RawApplicationHead (key : U32) : RawTerm → Nat → Prop where
  | const (us : List U32) : RawApplicationHead key (.const key us) 0
  | app {fn arg : RawTerm} {count : Nat} :
      RawApplicationHead key fn count → RawApplicationHead key (.app fn arg) (count + 1)

private theorem read_application {W : World} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {e : U32} {F A : RawTerm} (raw : RawTermDenotes nodes e (.app F A)) :
    ∃ f a, W.node e = some (.App f a) ∧ RawTermDenotes nodes f F ∧ RawTermDenotes nodes a A := by
  cases raw with
  | app node left right => exact ⟨_, _, agrees _ _ node, left, right⟩

private theorem raw_eval_opaque_application {W : World} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {key e : U32} {τ : RawTerm} {count : Nat} {value : CVal} {σ : CEnv}
    (opaqueHead : W.cls key = .Opaque)
    (raw : RawTermDenotes nodes e τ) (head : RawApplicationHead key τ count)
    (eval : Derives W Δ (.eval σ e value)) :
    ∃ levels args, args.length = count ∧ value = .neutral (.const key levels .Opaque) args := by
  induction head generalizing e value
  case const us =>
    cases raw with
    | const cell =>
      have node := agrees _ _ cell
      cases eval
      case const argsAt cls read result =>
        rw [node] at read
        obtain ⟨rfl, rfl⟩ := expr_ast.Node.Const.inj (Option.some.inj read)
        have clsEq := cls
        simp only [World.ClassFits, opaqueHead, or_self] at clsEq
        rw [clsEq] at result
        subst_vars
        exact ⟨_, [], rfl, rfl⟩
      all_goals simp_all
  case app fn arg count head ih =>
    obtain ⟨f, a, node, fnRead, argRead⟩ := read_application agrees raw
    cases eval
    case app fnEval argEval read applyEval =>
      rw [node] at read
      obtain ⟨rfl, rfl⟩ := expr_ast.Node.App.inj (Option.some.inj read)
      obtain ⟨levels, args, count, rfl⟩ := ih fnRead fnEval
      cases applyEval with
      | neutralApp _ => exact ⟨_, _, by simp [count], rfl⟩
      | stuckApp hs => cases hs
    all_goals simp_all

private theorem quotient_family_application {W : World} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {key e : U32} {τ : RawTerm} {value : CVal} {σ : CEnv}
    {family : DeclInfo} {A B : RawTerm} {u : U32}
    (row : W.decl key = some family) (kind : family.kind = .Quot "type")
    (familyType : RawTermDenotes nodes family.ty (.pi A (.pi B (.sort u))))
    (raw : RawTermDenotes nodes e τ) (head : RawApplicationHead key τ 2)
    (eval : Derives W Δ (.eval σ e value)) :
    QuotientNeutralType W Δ value key := by
  have opaqueHead : W.cls key = .Opaque := by simp [World.cls, row, classOf, kind]
  obtain ⟨levels, args, len, rfl⟩ := raw_eval_opaque_application agrees opaqueHead raw head eval
  obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
    cases args with
    | nil => simp at len
    | cons a rest =>
      cases rest with
      | nil => simp at len
      | cons b tail =>
        have empty : tail = [] := by simpa using len
        exact ⟨a, b, by rw [empty]⟩
  exact ⟨levels, [a, b], family, rfl, row, kind, fun _ => raw_quot_type_spine agrees row familyType⟩

private theorem rigid_value_type {W : World} {Δ : Ctx} {g : Grade} {k : Nat} {d τ : CVal}
    (typing : Derives W Δ (.vtype g (.rigidVar k d) τ)) : τ = d := by
  generalize equation : Form.vtype g (.rigidVar k d) τ = f at typing
  induction typing generalizing g
  case vNeutral head spine _ _ =>
    cases equation
    cases head
    cases spine
    rfl
  case vtypeVariant variant _ ih =>
    cases equation
    unfold CVal.rigidVar at variant
    cases variant with
    | neutral head args =>
      cases head
      cases args
      exact ih rfl
  case vtypeIOOfFull _ ih =>
    cases equation
    exact ih rfl
  all_goals cases equation
  simp_all [CVal.rigidVar, IsPi]
private theorem infer_pi_readback {W : World} {Δ : Ctx} {σ : CEnv} {e dom body : U32}
    {τ : CVal} (node : W.node e = some (.Pi dom body))
    (infer : Derives W Δ (.infer .full σ e τ)) :
    ∃ σ' value k domType result, σ'.Restricts σ ∧ Derives W Δ (.eval σ' dom value) ∧ Derives W Δ (.infer .full σ' dom domType) ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k value)) body result) := by
  generalize equation : Form.infer .full σ e τ = f at infer
  induction infer generalizing σ e τ
  case inferPi read domain _ eval _ _ bodyInfer _ _ _ _ _ _ =>
    cases equation
    rw [node] at read
    obtain ⟨rfl, rfl⟩ := expr_ast.Node.Pi.inj (Option.some.inj read)
    exact ⟨_, _, _, _, _, CEnv.Restricts.refl _, eval, domain, bodyInfer⟩
  case inferAgree _ smaller _ ih =>
    cases equation
    obtain ⟨σ', value, k, domType, result, keep, eval, domain, bodyInfer⟩ := ih node rfl
    exact ⟨σ', value, k, domType, result, keep.trans smaller, eval, domain, bodyInfer⟩
  all_goals cases equation
  all_goals simp_all

private theorem with_direction {d : Bool} {P : Prop} (yes : d = true → P) (no : d = false → P) : P := by
  cases d
  · exact no rfl
  · exact yes rfl

private theorem infer_app_readback {W : World} {Δ : Ctx} {σ : CEnv} {e fn arg : U32}
    {τ : CVal} (node : W.node e = some (.App fn arg))
    (noLam : ∀ a b, W.node fn ≠ some (.Lam a b))
    (infer : Derives W Δ (.infer .full σ e τ)) :
    ∃ σ' T P D B v, σ'.Restricts σ ∧ Derives W Δ (.infer .full σ' fn T) ∧
      Derives W Δ (.whnf T P) ∧ Derives W Δ (.dom P D) ∧ Derives W Δ (.infer .full σ' arg B) ∧
      (Derives W Δ (.conv D B) ∨ Derives W Δ (.conv B D)) ∧ Derives W Δ (.inst P v τ) := by
  generalize equation : Form.infer .full σ e τ = f at infer
  induction infer generalizing σ e τ
  case appFullUses read typed head pi dom proved yes no eval instantiate _ _ _ _ _ _ _ _ =>
    cases equation
    rw [node] at read
    obtain ⟨rfl, rfl⟩ := expr_ast.Node.App.inj (Option.some.inj read)
    refine ⟨_, _, _, _, _, _, CEnv.Restricts.refl _, typed, head, dom, proved, ?_, instantiate⟩
    exact with_direction (fun h => .inl (yes h)) (fun h => .inr (no h))
  case appFullAvoids read typed head pi dom proved yes no avoided instantiate _ _ _ _ _ _ _ =>
    cases equation
    rw [node] at read
    obtain ⟨rfl, rfl⟩ := expr_ast.Node.App.inj (Option.some.inj read)
    refine ⟨_, _, _, _, _, _, CEnv.Restricts.refl _, typed, head, dom, proved, ?_, instantiate⟩
    exact with_direction (fun h => .inl (yes h)) (fun h => .inr (no h))
  case appFullLamClosed read shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases equation
    rw [node] at read
    obtain ⟨rfl, rfl⟩ := expr_ast.Node.App.inj (Option.some.inj read)
    exact (noLam _ _ shape).elim
  case inferAgree _ smaller _ ih =>
    cases equation
    obtain ⟨σ', T, P, D, B, v, keep, rest⟩ := ih node rfl
    exact ⟨σ', T, P, D, B, v, keep.trans smaller, rest⟩
  all_goals cases equation
  all_goals simp_all

private theorem infer_const_readback {W : World} {Δ : Ctx} {σ : CEnv} {e key : U32}
    {args : expr_ast.universe_args.UniverseArgs} {τ : CVal}
    (node : W.node e = some (.Const key args))
    (infer : Derives W Δ (.infer .full σ e τ)) :
    ∃ levels, Derives W Δ (.constType key levels τ) := by
  generalize equation : Form.infer .full σ e τ = f at infer
  induction infer generalizing σ e τ
  case inferConst read _ _ _ _ ty _ =>
    cases equation
    rw [node] at read
    obtain ⟨rfl, rfl⟩ := expr_ast.Node.Const.inj (Option.some.inj read)
    exact ⟨_, ty⟩
  case inferAgree _ _ _ ih =>
    cases equation
    exact ih node rfl
  all_goals cases equation
  all_goals simp_all

private theorem read_bound {W : World} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {e : U32} {i : Nat} (raw : RawTermDenotes nodes e (.bound i)) :
    ∃ j, W.node e = some (.Bound j) ∧ j.val = i := by
  cases raw with
  | bound cell => exact ⟨_, agrees _ _ cell, rfl⟩

private theorem read_const {W : World} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {e key : U32} {us : List U32} (raw : RawTermDenotes nodes e (.const key us)) :
    ∃ args, W.node e = some (.Const key args) := by
  cases raw with
  | const cell => exact ⟨_, agrees _ _ cell⟩

private theorem ctor_application_type {W : World} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {ctor family e : U32} {sig : DeclInfo} {σ : CEnv} {result : CVal} {ls callLevels : List U32}
    {A B C α rel repr familyArg1 familyArg2 : RawTerm}
    (row : W.decl ctor = some sig)
    (rawType : RawTermDenotes nodes sig.ty (.pi A (.pi B (.pi C (.app (.app (.const family ls) familyArg1) familyArg2)))))
    (raw : RawTermDenotes nodes e (.app (.app (.app (.const ctor callLevels) α) rel) repr))
    (infer : Derives W Δ (.infer .full σ e result)) :
    ∃ ty captured, RawTermDenotes nodes ty (.app (.app (.const family ls) familyArg1) familyArg2) ∧
      Derives W Δ (.eval captured ty result) := by
  obtain ⟨second, _, atRoot, secondRaw, _⟩ := read_application agrees raw
  obtain ⟨first, _, atSecond, firstRaw, _⟩ := read_application agrees secondRaw
  obtain ⟨head, _, atFirst, headRaw, _⟩ := read_application agrees firstRaw
  obtain ⟨_, atHead⟩ := read_const agrees headRaw
  obtain ⟨_, _, _, _, _, _, _, secondInf, secondHead, _, _, _, atThird⟩ :=
    infer_app_readback atRoot (by intro a b; rw [atSecond]; intro h; cases h) infer
  obtain ⟨_, _, _, _, _, _, _, firstInf, firstHead, _, _, _, atSecondArg⟩ :=
    infer_app_readback atSecond (by intro a b; rw [atFirst]; intro h; cases h) secondInf
  obtain ⟨_, _, _, _, _, _, _, constant, constHead, _, _, _, atFirstArg⟩ :=
    infer_app_readback atFirst (by intro a b; rw [atHead]; intro h; cases h) firstInf
  obtain ⟨_, constructor⟩ := infer_const_readback atHead constant
  cases constructor with
  | constType found _ _ evaluated =>
    cases Option.some.inj (row.symm.trans found)
    obtain ⟨_, _, restRaw, restEval⟩ := raw_pi_inst agrees rawType evaluated constHead atFirstArg
    obtain ⟨_, _, bodyRaw, bodyEval⟩ := raw_pi_inst agrees restRaw restEval firstHead atSecondArg
    exact raw_pi_inst agrees bodyRaw bodyEval secondHead atThird

private theorem quotient_ind_family_of_inference {W : World} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    (agrees : ∀ (key : U32) node, nodes key.val = some node → W.node key = some node)
    {ty family ctor other : U32} {u : U32} {τ : CVal}
    {famInfo ctorInfo otherInfo : DeclInfo} {A B C A₁ B₁ A₂ B₂ familyArg1 familyArg2 : RawTerm}
    {l₁ l₂ : U32} {levels : List U32}
    (familyRow : W.decl family = some famInfo) (familyTag : famInfo.kind = .Quot "type")
    (sameFamilyType : RawTermDenotes nodes famInfo.ty (.pi A₁ (.pi B₁ (.sort l₁))))
    (otherRow : W.decl other = some otherInfo) (otherTag : otherInfo.kind = .Quot "type")
    (otherFamilyType : RawTermDenotes nodes otherInfo.ty (.pi A₂ (.pi B₂ (.sort l₂))))
    (ctorRow : W.decl ctor = some ctorInfo)
    (ctorType : RawTermDenotes nodes ctorInfo.ty
      (.pi A (.pi B (.pi C (.app (.app (.const other levels) familyArg1) familyArg2)))))
    (raw : RawTermDenotes nodes ty (quotIndRaw family ctor u))
    (infer : Derives W Δ (.infer .full CEnv.empty ty τ)) :
    family = other := by
  unfold quotIndRaw at raw
  obtain ⟨_, _, αPi, _, insideAlpha⟩ := read_pi agrees raw
  obtain ⟨_, _, relPi, _, insideRel⟩ := read_pi agrees insideAlpha
  obtain ⟨_, _, betaPi, predicate, insideBeta⟩ := read_pi agrees insideRel
  obtain ⟨_, _, branchPi, branchType, _⟩ := read_pi agrees insideBeta
  obtain ⟨_, _, argPi, _, branchBody⟩ := read_pi agrees branchType
  obtain ⟨use, _, atUse, useRaw, applied⟩ := read_application agrees branchBody
  obtain ⟨betaIndex, atBeta, betaOne⟩ := read_bound agrees useRaw
  obtain ⟨_, _, _, _, _, _, _, _, inner⟩ := infer_pi_readback αPi infer
  obtain ⟨_, _, _, _, _, _, _, _, inner⟩ := infer_pi_readback relPi inner
  obtain ⟨_, betaVal, betaLvl, _, _, _, betaEval, _, inner⟩ := infer_pi_readback betaPi inner
  obtain ⟨_, _, _, _, _, toBeta, _, branchChecks, _⟩ := infer_pi_readback branchPi inner
  obtain ⟨_, branchArg, index, _, _, toBranch, _, _, bodyChecks⟩ := infer_pi_readback argPi branchChecks
  obtain ⟨_, betaType, normalizedBeta, expect, actual, _, toBody, headTyping, weakHead, domain, ctorTyping,
    compares, _⟩ := infer_app_readback atUse (by intro a b; rw [atBeta]; intro h; cases h) bodyChecks
  obtain ⟨boundValue, inContext, typeOfBeta⟩ := infer_bound_readback atBeta headTyping
  have found := toBody.2 _ _ inContext
  rw [betaOne, CEnv.cell_push_succ] at found
  have fromBranch := toBranch.2 _ _ found
  have fromBeta := toBeta.2 _ _ fromBranch
  rw [CEnv.cell_push_zero] at fromBeta
  cases Option.some.inj fromBeta
  cases rigid_value_type typeOfBeta
  obtain ⟨_, _, _, betaShape, predicateType, _⟩ := raw_eval_pi agrees predicate betaEval
  rw [betaShape] at weakHead
  have same := whnf_eq_of_stuck (fun _ step => by cases step) weakHead
  subst normalizedBeta
  cases domain with
  | domPi domEval =>
    have expected := quotient_family_application agrees familyRow familyTag sameFamilyType
      predicateType (.app (.app (.const _))) domEval
    obtain ⟨_, _, inferred, atCtor⟩ := ctor_application_type agrees ctorRow ctorType applied ctorTyping
    have obtained := quotient_family_application agrees otherRow otherTag otherFamilyType
      inferred (.app (.app (.const _))) atCtor
    rcases compares with comparison | comparison
    · exact quotient_neutral_heads_preserved comparison family other expected obtained
    · exact (quotient_neutral_heads_preserved comparison other family obtained expected).symm

/-- A successful `Quot.ind` check selects a constructor of the selected quotient family.
The sort check types the induction motive applied to `Quot.mk`, so its domain and the
constructor's result must have the same quotient head. -/
theorem quotient_ind_checked_family {cfg : limits.Config} {input output : parse.Input} {d : env.Decl} {family ctor other : U32}
    {eq : Option U32} {rows : U32 → Option env.Decl}
    {familyRow ctorRow otherRow : env.Decl}
    {A B C A₁ B₁ A₂ B₂ familyArg1 familyArg2 : RawTerm} {l₁ l₂ : U32} {ctorLevels : List U32}
    (call : quotient.check_primitive cfg input d (toStr "ind") family ctor eq = .ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t) (live : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (closed : TermClosed input.t d.ty)
    (atFamily : rows family = some familyRow) (familyTag : familyRow.kind = .Quot "type")
    (familyType : RawTermDenotes (termCell input.t.scope) familyRow.ty (.pi A₁ (.pi B₁ (.sort l₁))))
    (atOther : rows other = some otherRow) (otherTag : otherRow.kind = .Quot "type")
    (otherType : RawTermDenotes (termCell input.t.scope) otherRow.ty (.pi A₂ (.pi B₂ (.sort l₂))))
    (atCtor : rows ctor = some ctorRow)
    (ctorType : RawTermDenotes (termCell input.t.scope) ctorRow.ty
      (.pi A (.pi B (.pi C (.app (.app (.const other ctorLevels) familyArg1) familyArg2))))) :
    family = other := by
  obtain ⟨stage, context, type, _, _, _, envEq, nodes, _, _, raw, infer, _⟩ :=
    quotient_primitive_infer call store levels inst live closed
  let W := { engineWorld stage.en with authorized := fun _ => False }
  have table : EnvRows stage.en.env rows := envEq.symm ▸ live.table
  have read (key : U32) (row : env.Decl) (found : rows key = some row) :
      W.decl key = some (declInfo row) := by
    change (engineWorld stage.en).decl key = _
    rw [engineWorld_decl_rows table, found]
    rfl
  have agrees : ∀ (key : U32) node, termCell stage.en.t.scope key.val = some node → W.node key = some node :=
    fun _ _ h => h
  have notType : toStr "ind" ≠ toStr "type" := by
    intro same
    have wrong := (toStr_eq_iff (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)).mp same
    exact (by decide : "ind" ≠ "type") wrong
  have notCtor : toStr "ind" ≠ toStr "ctor" := by
    intro same
    have wrong := (toStr_eq_iff (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)).mp same
    exact (by decide : "ind" ≠ "ctor") wrong
  have notLift : toStr "ind" ≠ toStr "lift" := by
    intro same
    have wrong := (toStr_eq_iff (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)).mp same
    exact (by decide : "ind" ≠ "lift") wrong
  simp only [quotSigRaw, notType, notCtor, notLift, ↓reduceIte] at raw
  exact quotient_ind_family_of_inference agrees
    (famInfo := declInfo familyRow) (ctorInfo := declInfo ctorRow) (otherInfo := declInfo otherRow)
    (read family familyRow atFamily) familyTag (familyType.mono nodes.cells)
    (read other otherRow atOther) otherTag (otherType.mono nodes.cells)
    (read ctor ctorRow atCtor) (ctorType.mono nodes.cells) raw infer

end Layered.Check

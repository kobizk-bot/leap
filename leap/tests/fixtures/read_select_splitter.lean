module

public section

namespace T

inductive Lv where
  | zero
  | succ (u : Lv)
  | param (n : Nat)

@[expose] def subst (ks : List Nat) (vs : List Lv) : Lv → Lv
  | .zero => .zero
  | .succ l => .succ (subst ks vs l)
  | .param n => go ks vs n
where
  go : List Nat → List Lv → Nat → Lv
  | k :: ks, v :: vs, n => if k = n then v else go ks vs n
  | _, _, n => .param n

@[expose] def eval (φ : Nat → Nat) : Lv → Nat
  | .zero => 0
  | .succ l => eval φ l + 1
  | .param n => φ n

@[expose] def substFn (φ : Nat → Nat) : List Nat → List Lv → Nat → Nat
  | k :: ks, v :: vs, n => if k = n then eval φ v else substFn φ ks vs n
  | _, _, n => φ n

theorem eval_subst_go (φ : Nat → Nat) (ks : List Nat) (vs : List Lv) (n : Nat) :
    eval φ (subst.go ks vs n) = substFn φ ks vs n := by
  fun_induction subst.go with grind [eval, substFn]

end T

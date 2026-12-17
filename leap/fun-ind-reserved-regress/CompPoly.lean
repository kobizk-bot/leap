module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapFunIndReservedRegress

def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

def structuralInd := @count.induct
def structuralUnfolding := @count.induct_unfolding

theorem structuralUse (n : Nat) : n = n := by
  induction n using count.induct with
  | case1 => rfl
  | case2 n ih => rfl

def down (n : Nat) : Nat :=
  if h : n > 0 then down (n - 1) + 1 else 0
termination_by n
decreasing_by omega

def wfInd := @down.induct
def wfUnfolding := @down.induct_unfolding

def choose (b : Bool) : Nat := if b then 1 else 0

def caseSplit := @choose.fun_cases
def caseUnfolding := @choose.fun_cases_unfolding

def dependent : (n : Nat) → Fin (n + 1) → Nat
  | 0, _ => 0
  | _ + 1, i => i.val

def dependentCases := @dependent.fun_cases_unfolding

def proofCount : List Nat → Nat
  | [] => 0
  | _ :: xs => proofCount xs + 2

theorem asyncPrinciple : True := by
  have principle := @proofCount.induct_unfolding
  trivial

end LeapFunIndReservedRegress
end

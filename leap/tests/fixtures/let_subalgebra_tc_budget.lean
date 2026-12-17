-- Regression test for let-bound values whose metavariables trigger `whnf_let_mvar`
-- during a nested structure-projection chain unification (`Subalgebra -> Subsemiring
-- -> Submonoid -> Subsemigroup -> carrier`). Speculative rolled-back checkpoints inside
-- `defeq` must not invalidate `defeq_local`, otherwise type-class search repeats the
-- failing projection comparisons exponentially (5x-10x stock's work).

class MySemiring (A : Type) where
  zero : A

class MyCommSemiring (A : Type) extends MySemiring A

class MyCommRing (A : Type) extends MyCommSemiring A

class MyAlgebra (R A : Type) [MyCommSemiring R] [MySemiring A] where
  toFun : R → A

class MySemiNorm (A : Type) extends MyCommRing A where
  norm : A → Nat

structure MySet (A : Type) where
  Mem : A → Prop

class MySetLike (S : Type) (A : outParam Type) where
  coe : S → MySet A

instance {S A : Type} [MySetLike S A] : CoeSort S Type where
  coe s := { x : A // (MySetLike.coe s).Mem x }

structure MySubsemigroup (A : Type) where
  carrier : MySet A

structure MySubmonoid (A : Type) extends MySubsemigroup A where
  one_mem : True

structure MySubsemiring (A : Type) extends MySubmonoid A where
  zero_mem : True

structure MySubalgebra (R A : Type) [MyCommSemiring R] [MySemiring A] [MyAlgebra R A]
    extends MySubsemiring A where
  alg_mem : True

instance {R A : Type} [MyCommSemiring R] [MySemiring A] [MyAlgebra R A] :
    MySetLike (MySubalgebra R A) A where
  coe s := s.toMySubsemiring.toMySubmonoid.toMySubsemigroup.carrier

class MyTarget (X : Type) where
  ok : True

instance (priority := high) MySubalgebra.target
    {R A : Type} [MyCommRing R] [MySemiNorm A] [MyAlgebra R A]
    (s : MySubalgebra R A) : MyTarget s :=
  ⟨trivial⟩

instance (priority := low) fallbackTarget (X : Type) : MyTarget X :=
  ⟨trivial⟩

def mkRange {R A : Type} [MyCommSemiring R] [MySemiring A] [MyAlgebra R A] : MySubalgebra R A :=
  { carrier := ⟨fun _ => True⟩, one_mem := trivial, zero_mem := trivial, alg_mem := trivial }

section Test
variable {B A : Type} [iB : MyCommRing B] [iA : MyCommRing A] [iAlg : MyAlgebra B A]

set_option synthInstance.maxHeartbeats 120

example (R : MySubalgebra B A) : MyTarget R := inferInstance

example : True := by
  let R : MySubalgebra B A := mkRange
  have : MyTarget R := inferInstance
  exact this.ok

example : True := by
  let R : MySubalgebra B A := @mkRange B A iB.toMyCommSemiring iA.toMyCommSemiring.toMySemiring iAlg
  have : MyTarget R := inferInstance
  exact this.ok

example : True :=
  let R : MySubalgebra B A := mkRange
  have : MyTarget R := inferInstance
  this.ok

end Test

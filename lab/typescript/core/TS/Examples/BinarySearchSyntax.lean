import TS.Syntax
import TS.KernelRfl
import TS.Examples.BinarySearch

namespace TS.Examples
open TS Tm Cm Member

/-- The syntax of `binarySearch`, in the context `[target, array]`. -/
def binarySearchSyntax : Cm Δ [.int, .array .int] .int :=
  -- have lo := 0; have hi := length array - 1
  lett (int 0) <|
  lett (sub (Tm.length (var (there (there here)))) (int 1)) <|
  -- context: hi, lo, target, array
  bind
    (Cm.loop (pair none (pair (var (there here)) (var here))) <|
      -- context: __s, hi, lo, target, array
      lett (snd (var here)) <|
      lett (fst (var here)) <|
      lett (snd (var (there here))) <|
      -- context: hi', lo', __s', __s, hi, lo, target, array
      ite (.le (var (there here)) (var here))
        (bind (Cm.chk (add (var (there here)) (var here))) <|
          lett (div (var here) (int 2)) <|
          -- context: mid, sum, hi', lo', __s', __s, hi, lo, target, array
          bind (Cm.read (var (there (there (there (there (there (there (there (there (there here))))))))))
            (var here)) <|
          -- context: x, mid, sum, hi', lo', ...
          ite (.eq (var here) (var (there (there (there (there (there (there (there (there (there here)))))))))))
            (Cm.pure (done (pair (some (var (there here)))
              (pair (var (there (there (there (there here))))) (var (there (there (there here))))))))
            (ite (.lt (var (there (there (there (there (there (there (there (there (there here)))))))))) (var here))
              (lett (sub (var (there here)) (int 1)) <|
                Cm.pure (yield (pair none (pair (var (there (there (there (there (there here)))))) (var here)))))
              (lett (add (var (there here)) (int 1)) <|
                Cm.pure (yield (pair none (pair (var here) (var (there (there (there (there here)))))))))))
        (Cm.pure (done (pair none (pair (var (there here)) (var here)))))) <|
  -- context: __s, hi, lo, target, array
  lett (fst (var here)) <|
  optCase (var here) (Cm.pure (var here)) (Cm.pure (int (-1)))

/-- The imported function is the meaning of its syntax. -/
theorem binarySearch_eq (array : Array Int) (target : Int) :
    binarySearch array target = (binarySearchSyntax (Δ := [])).denote FnEnv.nil (target, array, ()) := by
  kernel_rfl

end TS.Examples

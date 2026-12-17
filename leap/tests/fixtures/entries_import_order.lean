import CompPoly.Data.Bytes.Bias
import CompPoly.Bivariate.CMvEquiv

-- Both imports register entries under the same keys: a `cases` eliminator for `Nat`, a default instance of `Dflt`,
-- the alias `target` and an `@[ext]` theorem for `Pt`. Each time the import adds `CompPoly.Bivariate.CMvEquiv`'s later,
-- as this module imports it later, whatever order the build loaded the two modules in.

#guard_msgs in
example (n : Nat) : True := by
  cases n with
  | zeroB => trivial
  | succB m => trivial

#guard_msgs in
example : Dflt.val (α := _) = 2 := rfl

/-- info: AliasB.target : Nat -/
#guard_msgs in
#check target

#guard_msgs in
example (p q : Pt) (h : p.x = q.x) : p = q := by
  ext
  · trivial
  · exact h

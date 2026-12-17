/-! `sparseCasesOnCacheExt` keys on `env.header.isModule && !env.isExporting`, so in a non-`module` file
a `private` declaration's `_sparseCasesOn` is cached with `isPrivate := false` and reused by subsequent
private and public matchers, letting `matcherExt` share the matcher (and avoiding extra namespaces). -/

namespace SparseCasesOnReuse

inductive BigForm where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
  | c10 | c11 | c12 | c13 | c14 | c15 | c16 | c17 | c18 | c19
  | conv (x y : Nat)
  | cong (x y : Nat)

private def Distinct (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => x = k → y = 0 → False
  | _ => True

private def DistinctRev (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => x = 0 → y = k → False
  | _ => True

def PublicDistinct (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => x = k → y = k → False
  | _ => True

inductive RKind where
  | val | head | elim | spine | env

@[reducible] def RKind.Handle : RKind → Type
  | .val => Nat
  | .head => Bool
  | .elim => String
  | .spine => Nat
  | .env => Unit

@[reducible] def RKind.Code : RKind → Type
  | .val => Nat
  | .head => Bool
  | .elim => String
  | .spine => List Nat
  | .env => Unit

inductive Reads : (k : RKind) → k.Handle → k.Code → Prop
  | nil : Reads .spine 0 []

private theorem elims_loop_aux {k h c} (hr : Reads k h c) :
    match k, h, c with
    | .spine, sp, es => sp = 0 ∧ es = []
    | _, _, _ => True := by
  cases hr; exact ⟨rfl, rfl⟩

private theorem elims_loop_origins_aux {k h c} (hr : Reads k h c) :
    match k, h with
    | .spine, sp => sp = 0
    | _, _ => True := by
  cases hr; rfl

end SparseCasesOnReuse

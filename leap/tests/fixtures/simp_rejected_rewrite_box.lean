module

@[expose] public section

/-! A proof-carrying box with a simp lemma whose left side matches any box by proof irrelevance, leaving the box on
its right unassigned. -/

structure RewriteBox (p : Prop) : Type where
  mk :: (h : p)

def RewriteBox.unbox {p : Prop} (b : RewriteBox p) : p := b.h

@[simp] theorem RewriteBox.mk_unbox {p : Prop} (b : RewriteBox p) : RewriteBox.mk b.unbox = b := rfl

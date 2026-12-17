/-! A class-typed definition left semireducible is warned about at its whole command: the declaration with its
modifiers and doc comment, or the `mutual` block. -/

/-- The order. -/
noncomputable def classRefOrdA : WellFoundedRelation Nat :=
  invImage (fun n => n) Nat.lt_wfRel

def classRefOrdB : WellFoundedRelation Nat :=
  invImage (fun n => n) Nat.lt_wfRel

mutual
/-- The first. -/
def classRefMutA : WellFoundedRelation Nat :=
  invImage (fun n => n) Nat.lt_wfRel

def classRefMutB : WellFoundedRelation Nat :=
  invImage (fun n => n) Nat.lt_wfRel
end

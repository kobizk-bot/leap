module

public import Model.Host
public import Model.Const
public import Model.Quot
public import Model.Inductive
public import Model.Query

/-!
# Model transition system, invariant, and soundness

`RowsOf`, `CheckEv`, `Checks`, `Call`, `Outcome`, `K.FlushOK`, `Step`, `Inv`,
`Sound`, `inv_init`, `inv_step`, `sound_of_inv`, and `K_sound`.
-/

@[expose] public section

namespace Model

/-! ### Literal-support names and syntactic literal-occurrence predicates -/

/-- The three names required to support a natural-number literal (`NAT_LITERAL_NAMES`, `term.rs:70`). -/
def natLitNames : List Name := [`Nat, `Nat.zero, `Nat.succ]

/-- The ten names required to support a string literal (`STRING_LITERAL_NAMES`, `term.rs:72`). -/
def strLitNames : List Name :=
  [`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
   `Nat, `Nat.zero, `Nat.succ]

/-- Whether `t : Term` contains a `.natLit` leaf. -/
def TermHasNatTree : Term → Prop
  | .natLit _ => True
  | .app f a | .lam f a | .pi f a => TermHasNatTree f ∨ TermHasNatTree a
  | .letE t v b => TermHasNatTree t ∨ TermHasNatTree v ∨ TermHasNatTree b
  | .proj _ _ s => TermHasNatTree s
  | _ => False

/-- Whether `t : Term` contains a `.strLit` leaf. -/
def TermHasStrTree : Term → Prop
  | .strLit _ => True
  | .app f a | .lam f a | .pi f a => TermHasStrTree f ∨ TermHasStrTree a
  | .letE t v b => TermHasStrTree t ∨ TermHasStrTree v ∨ TermHasStrTree b
  | .proj _ _ s => TermHasStrTree s
  | _ => False

/-- Whether a row's type, definition body, or recursor rule RHS contains a `.natLit` leaf. -/
def RowHasNatTree (r : Row) : Prop :=
  TermHasNatTree r.type ∨
  match r.kind with
  | .definition v _ => TermHasNatTree v
  | .recursor _ _ _ _ rules _ _ => ∃ rl ∈ rules, TermHasNatTree rl.rhs
  | _ => False

/-- Whether a row's type, definition body, or recursor rule RHS contains a `.strLit` leaf. -/
def RowHasStrTree (r : Row) : Prop :=
  TermHasStrTree r.type ∨
  match r.kind with
  | .definition v _ => TermHasStrTree v
  | .recursor _ _ _ _ rules _ _ => ∃ rl ∈ rules, TermHasStrTree rl.rhs
  | _ => False

/-- Whether a submitted declaration's types or values contain a `.natLit` leaf. -/
def DeclHasNatTree : Decl → Prop
  | .axiom s _ | .quotient s _ => TermHasNatTree s.type
  | .definition s v _ _ | .theorem s v | .opaque s v _ => TermHasNatTree s.type ∨ TermHasNatTree v
  | .inductive _ types =>
      ∃ t ∈ types, TermHasNatTree t.sig.type ∨ ∃ c ∈ t.ctors, TermHasNatTree c.sig.type
  | .mutualDefs defs _ => ∃ m ∈ defs, TermHasNatTree m.sig.type ∨ TermHasNatTree m.value

/-- Whether a submitted declaration's types or values contain a `.strLit` leaf. -/
def DeclHasStrTree : Decl → Prop
  | .axiom s _ | .quotient s _ => TermHasStrTree s.type
  | .definition s v _ _ | .theorem s v | .opaque s v _ => TermHasStrTree s.type ∨ TermHasStrTree v
  | .inductive _ types =>
      ∃ t ∈ types, TermHasStrTree t.sig.type ∨ ∃ c ∈ t.ctors, TermHasStrTree c.sig.type
  | .mutualDefs defs _ => ∃ m ∈ defs, TermHasStrTree m.sig.type ∨ TermHasStrTree m.value

theorem TermHasStrTree_rename (φ : Renaming) :
    ∀ t : Term, TermHasStrTree (t.rename φ) ↔ TermHasStrTree t
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => Iff.rfl
  | .app f a | .lam f a | .pi f a => by
      simp [Term.rename, TermHasStrTree, TermHasStrTree_rename φ f, TermHasStrTree_rename φ a]
  | .letE t v b => by
      simp [Term.rename, TermHasStrTree, TermHasStrTree_rename φ t, TermHasStrTree_rename φ v,
        TermHasStrTree_rename φ b]
  | .proj _ _ s => by simp [Term.rename, TermHasStrTree, TermHasStrTree_rename φ s]

theorem RowHasStrTree_rename (φ : Renaming) (r : Row) :
    RowHasStrTree (r.rename φ) ↔ RowHasStrTree r := by
  unfold RowHasStrTree
  cases hk : r.kind with
  | «axiom» | «opaque» | former _ _ _ _ _ _ _ _ _ | ctor _ _ _ | quotient _ _ _ =>
      simp [Row.rename, Kind.rename, hk, TermHasStrTree_rename]
  | definition v hs =>
      simp [Row.rename, Kind.rename, hk, TermHasStrTree_rename]
  | recursor np ni nm nmin rules k ind =>
      simp only [Row.rename, Kind.rename, hk, TermHasStrTree_rename, List.mem_map]
      constructor
      · rintro (ht | ⟨_, ⟨rl₀, hrl₀, rfl⟩, hstr⟩)
        · exact Or.inl ht
        · exact Or.inr ⟨rl₀, hrl₀, (TermHasStrTree_rename φ rl₀.rhs).mp hstr⟩
      · rintro (ht | ⟨rl₀, hrl₀, hstr⟩)
        · exact Or.inl ht
        · exact Or.inr ⟨rl₀.rename φ, ⟨rl₀, hrl₀, rfl⟩, (TermHasStrTree_rename φ rl₀.rhs).mpr hstr⟩

theorem DeclHasStrTree_rename (φ : Renaming) (d : Decl) :
    DeclHasStrTree (d.rename φ) ↔ DeclHasStrTree d := by
  cases d with
  | «axiom» s _ | quotient s _ =>
      simp [Decl.rename, Signature.rename, DeclHasStrTree, TermHasStrTree_rename]
  | definition s v _ _ | «theorem» s v | «opaque» s v _ =>
      simp [Decl.rename, Signature.rename, DeclHasStrTree, TermHasStrTree_rename]
  | «inductive» np types =>
      simp only [Decl.rename, DeclHasStrTree, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hst⟩
        refine ⟨t, ht, ?_⟩
        simp only [IndDecl.rename, CtorDecl.rename, Signature.rename, List.mem_map] at hst
        rcases hst with h1 | ⟨_, ⟨c, hc, rfl⟩, h2⟩
        · exact Or.inl ((TermHasStrTree_rename φ t.sig.type).mp h1)
        · exact Or.inr ⟨c, hc, (TermHasStrTree_rename φ c.sig.type).mp h2⟩
      · rintro ⟨t, ht, hst⟩
        refine ⟨t.rename φ, ⟨t, ht, rfl⟩, ?_⟩
        simp only [IndDecl.rename, CtorDecl.rename, Signature.rename, List.mem_map]
        rcases hst with h1 | ⟨c, hc, h2⟩
        · exact Or.inl ((TermHasStrTree_rename φ t.sig.type).mpr h1)
        · exact Or.inr ⟨c.rename φ, ⟨c, hc, rfl⟩, (TermHasStrTree_rename φ c.sig.type).mpr h2⟩
  | mutualDefs defs sf =>
      simp only [Decl.rename, DeclHasStrTree, List.mem_map]
      constructor
      · rintro ⟨_, ⟨m, hm, rfl⟩, hst⟩
        exact ⟨m, hm, by simpa [MutualDef.rename, Signature.rename, TermHasStrTree_rename] using hst⟩
      · rintro ⟨m, hm, hst⟩
        exact ⟨m.rename φ, ⟨m, hm, rfl⟩,
          by simpa [MutualDef.rename, Signature.rename, TermHasStrTree_rename] using hst⟩

theorem TermHasNatTree_rename (φ : Renaming) :
    ∀ t : Term, TermHasNatTree (t.rename φ) ↔ TermHasNatTree t
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => Iff.rfl
  | .app f a | .lam f a | .pi f a => by
      simp [Term.rename, TermHasNatTree, TermHasNatTree_rename φ f, TermHasNatTree_rename φ a]
  | .letE t v b => by
      simp [Term.rename, TermHasNatTree, TermHasNatTree_rename φ t, TermHasNatTree_rename φ v,
        TermHasNatTree_rename φ b]
  | .proj _ _ s => by simp [Term.rename, TermHasNatTree, TermHasNatTree_rename φ s]

theorem RowHasNatTree_rename (φ : Renaming) (r : Row) :
    RowHasNatTree (r.rename φ) ↔ RowHasNatTree r := by
  unfold RowHasNatTree
  cases hk : r.kind with
  | «axiom» | «opaque» | former _ _ _ _ _ _ _ _ _ | ctor _ _ _ | quotient _ _ _ =>
      simp [Row.rename, Kind.rename, hk, TermHasNatTree_rename]
  | definition v hs =>
      simp [Row.rename, Kind.rename, hk, TermHasNatTree_rename]
  | recursor np ni nm nmin rules k ind =>
      simp only [Row.rename, Kind.rename, hk, TermHasNatTree_rename, List.mem_map]
      constructor
      · rintro (ht | ⟨_, ⟨rl₀, hrl₀, rfl⟩, hnat⟩)
        · exact Or.inl ht
        · exact Or.inr ⟨rl₀, hrl₀, (TermHasNatTree_rename φ rl₀.rhs).mp hnat⟩
      · rintro (ht | ⟨rl₀, hrl₀, hnat⟩)
        · exact Or.inl ht
        · exact Or.inr ⟨rl₀.rename φ, ⟨rl₀, hrl₀, rfl⟩, (TermHasNatTree_rename φ rl₀.rhs).mpr hnat⟩

theorem natLitNames_subset_fixedNames : ∀ nm ∈ natLitNames, nm ∈ fixedNames := by
  intro nm h
  simp only [natLitNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [fixedNames]

theorem strLitNames_subset_fixedNames : ∀ nm ∈ strLitNames, nm ∈ fixedNames := by
  intro nm h
  simp only [strLitNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fixedNames]

/-! ### Row layouts, check evidence, and host-parametric `Checks` -/

/-- Flagged row names installed in `before`. -/
def flaggedNames (before : List Entry) : List Name :=
  ((allRows before).filter fun r => r.unsafeFlag || r.partialFlag).map (·.name)

/-- Syntactic row layout installed by declaration `d` after `before`. -/
def RowsOf (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  match d with
  | .axiom sig false => RowsOfSafeConst before sig .axiom rs
  | .axiom sig true => RowsOfSingleFlagged before sig .axiom true false rs
  | .definition sig v h .safe => RowsOfSafeConst before sig (.definition v h) rs
  | .definition sig v h .«unsafe» => RowsOfSingleFlagged before sig (.definition v h) true false rs
  | .definition sig v h .«partial» => RowsOfSingleFlagged before sig (.definition v h) false true rs
  | .theorem sig _ => RowsOfSafeConst before sig .opaque rs
  | .opaque sig _ false => RowsOfSafeConst before sig .opaque rs
  | .opaque sig _ true => RowsOfSingleFlagged before sig .opaque true false rs
  | .quotient sig qk => RowsOfQuot before sig qk rs
  | .inductive np types =>
      BlockRows (logical before) (flaggedNames before) ⟨np, types⟩ rs
  | .mutualDefs defs sf => RowsOfMutualFlagged before defs sf rs

/-- Typed check evidence for declaration `d` with rows `rs` over predecessor `P`. -/
def CheckEv (P : Pred) (d : Decl) (rs : List Row) : Type :=
  match d with
  | .axiom sig false => ConstCheckEv P sig none false
  | .axiom _ true => PUnit
  | .definition sig v _ .safe => ConstCheckEv P sig (some v) false
  | .definition _ _ _ .«unsafe» => PUnit
  | .definition _ _ _ .«partial» => PUnit
  | .theorem sig v => ConstCheckEv P sig (some v) true
  | .opaque sig v false => ConstCheckEv P sig (some v) false
  | .opaque _ _ true => PUnit
  | .quotient sig _ => ConstCheckEv P sig none false
  | .inductive np types =>
      BlockCheckEv P ⟨np, types⟩ rs
  | .mutualDefs _ _ => PUnit

/-- Every constant name referenced by a row in `C` is itself the name of some row in `C`. -/
def RowRefsClosed (C : List Row) : Prop :=
  ∀ r ∈ C, ∀ n ∈ r.refs, ∃ r' ∈ C, r'.name = n

/-- Host-parametric check obligation: whenever the declaration's dependency cone is reference-closed
(every `Row.refs` entry of every row in the cone resolves inside the cone), the evidence holds in
every well-formed environment hosting the cone under any recursor-stable renaming. -/
def Checks (spelled : List Name) (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  RowRefsClosed (cone spelled before d rs) →
    ∀ (P : Pred) (ν : Renaming), Hosts P ν (cone spelled before d rs) → RecStable ν rs →
      Nonempty (CheckEv P (d.rename ν) (rs.map (·.rename ν)))

/-! ### Calls, outcomes, flush condition, and steps -/

inductive Call where
  | declare (d : Decl)
  | flush
  | query (q : Query)
  | checkpoint
  | commit
  | rollback
  | other
  deriving DecidableEq, Repr

/-- The unchecked entries pass their checks, each at its own position. -/
def K.FlushOK (k : K) : Prop :=
  ∀ i e, k.entries[i]? = some e → e.checked = false →
    Checks e.spelled (k.entries.take i) e.decl e.rows

inductive Outcome where
  | ok
  | err
  | answer (a : QueryAnswer)
  deriving DecidableEq, Repr

/-- Every constant referenced by a row of `rs` is a sibling row name, mentioned by `d`, in `sp`,
or already named in `cone sp before d List.nil` (co-signed Flag 2a-2). -/
def RefsInCone (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ r ∈ rs, ∀ n ∈ r.refs,
    n ∈ rs.map (·.name) ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ row ∈ cone sp before d List.nil, row.name = n

/-- `Step k c o k'`: call `c` in state `k` may return with outcome `o`, leaving `k'`. -/
inductive Step : K → Call → Outcome → K → Prop where
  | other {k o} : Step k .other o k
  | declareIdentical {k d} :
      k.failed = false → Identical k.entries d → Step k (.declare d) .ok k
  | declareNow {k d sp rs} :
      k.failed = false → Immediate d → sp ⊆ spelledNames → RowsOf k.entries d rs →
      Checks sp k.entries d rs →
      (∀ np types, d = .inductive np types →
        (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone sp k.entries d rs) →
      Step k (.declare d) .ok { k with entries := k.entries ++ ([⟨d, rs, true, sp⟩]) }
  | declareDeferred {k d sp rs} :
      k.failed = false → ¬ Immediate d → sp ⊆ spelledNames → RowsOf k.entries d rs →
      Step k (.declare d) .ok { k with entries := k.entries ++ ([⟨d, rs, false, sp⟩]) }
  | declareRefused {k d} :
      Step k (.declare d) .err { k with failed := true }
  | flush {k} :
      k.failed = false → k.FlushOK → Step k .flush .ok k.flushed
  | flushRefused {k} :
      Step k .flush .err { k with failed := true }
  | query {k q a} :
      k.failed = false → k.FlushOK → Answers k.flushed.entries q a →
      Step k (.query q) (.answer a) k.flushed
  | checkpoint {k} :
      k.failed = false → k.FlushOK →
      Step k .checkpoint .ok { k.flushed with marks := k.entries.length :: k.marks }
  | commit {k m ms} :
      k.failed = false → k.FlushOK → k.marks = m :: ms →
      Step k .commit .ok { k.flushed with marks := ms }
  | refusedBefore {k} (c : Call) :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) →
      Step k c .err k
  | refusedInFlush {k} (c : Call) :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) →
      Step k c .err { k with failed := true }
  | refusedAfter {k} (c : Call) :
      ((∃ q, c = .query q) ∨ c = .checkpoint) → k.failed = false → k.FlushOK →
      Step k c .err k.flushed
  | rollback {k m ms} :
      k.marks = m :: ms →
      Step k .rollback .ok ⟨k.entries.take m, ms, false⟩
  | rollbackRefused {k} :
      Step k .rollback .err k

/-! ### Invariant and `inv_init` / `inv_step` -/

/-- The invariant of reachable model states. -/
structure Inv (k : K) : Prop where
  rows : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e → RowsOf (k.entries.take i) e.decl e.rows
  checks : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e → e.checked = true →
    Checks e.spelled (k.entries.take i) e.decl e.rows
  spelled : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e → e.spelled ⊆ spelledNames
  refsInCone : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e →
    ∀ np types, e.decl = .inductive np types →
      (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
      RefsInCone e.spelled (k.entries.take i) e.decl e.rows
  marks : k.marks.Pairwise (· ≥ ·) ∧ ∀ m ∈ k.marks, m ≤ k.entries.length

/-- The checked prefix denotes a well-formed, supported environment. -/
def Sound (k : K) : Prop :=
  ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)

/-- A recursor row produced by `RowsOf` belongs to an inductive declaration together with its
layout alternative (`BlockUnsafeLayout` or `BlockLayoutPos`). -/
theorem RowsOf.recursor_in_inductive {before : List Entry} {d : Decl} {rs : List Row}
    (hro : RowsOf before d rs) {r : Row} (hr : r ∈ rs)
    (hk : ∃ np ni nm nmin rules kf ind, r.kind = .recursor np ni nm nmin rules kf ind) :
    ∃ (np0 : Nat) (types0 : List IndDecl),
      d = .inductive np0 types0 ∧
      (BlockUnsafeLayout ⟨np0, types0⟩ rs ∨
        ∃ syn : BlockSyn ⟨np0, types0⟩, BlockLayoutPos (logical before) ⟨np0, types0⟩ syn rs) := by
  obtain ⟨_, _, _, _, _, _, _, hkind⟩ := hk
  cases d with
  | «axiom» _ u =>
    cases u with
    | false => obtain ⟨_, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
    | true => obtain ⟨_, _, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
  | definition _ _ _ sf =>
    cases sf with
    | safe => obtain ⟨_, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
    | «unsafe» => obtain ⟨_, _, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
    | «partial» => obtain ⟨_, _, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
  | «theorem» _ _ =>
    obtain ⟨_, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
  | «opaque» _ _ u =>
    cases u with
    | false => obtain ⟨_, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
    | true => obtain ⟨_, _, _, _, hrs⟩ := hro; rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
  | quotient _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hro
    rw [hrs, List.mem_singleton] at hr; subst hr; cases hkind
  | mutualDefs _ _ =>
    obtain ⟨_, _, _, _, hrs⟩ := hro; rw [hrs] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; cases hkind
  | «inductive» np0 types0 =>
    obtain ⟨_, _, hlay⟩ := hro
    refine ⟨np0, types0, rfl, ?_⟩
    split at hlay
    · exact .inl hlay
    · exact .inr hlay

/-- Every recursor row in a reachable model state has `partialFlag = false`. -/
theorem Inv.recursor_not_partial {k : K} (h : Inv k) {r : Row} (hr : r ∈ allRows k.entries)
    (hk : ∃ np ni nm nmin rules kf ind, r.kind = .recursor np ni nm nmin rules kf ind) :
    r.partialFlag = false := by
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
  have hro := h.rows i e (by rw [← heq]; exact List.getElem?_eq_getElem hi)
  obtain ⟨_, _, -, hlay⟩ := hro.recursor_in_inductive hre hk
  rcases hlay with hU | ⟨_, hpos⟩
  · exact (hU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 r hre).2
  · exact (hpos.2.2.2.2.2.2.2.2.1 r hre).2
theorem inv_init : Inv K.init where
  rows i _ h := by simp [K.init] at h
  checks i _ h := by simp [K.init] at h
  spelled i _ h := by simp [K.init] at h
  refsInCone i _ h := by simp [K.init] at h
  marks := ⟨List.Pairwise.nil, fun _ h => by simp [K.init] at h⟩

/-! #### Invariance of `RowsOf` and `Checks` under setting `checked := true` -/

private def markChecked (es : List Entry) : List Entry :=
  es.map fun e => { e with checked := true }

private theorem allRows_markChecked (es : List Entry) :
    allRows (markChecked es) = allRows es := by
  simp [allRows, markChecked, List.flatMap_map]

private theorem logical_markChecked (es : List Entry) :
    logical (markChecked es) = logical es := by
  simp [logical, markChecked, List.flatMap_map]

private theorem flaggedNames_markChecked (es : List Entry) :
    flaggedNames (markChecked es) = flaggedNames es := by
  simp [flaggedNames, allRows_markChecked]

private theorem freshName_markChecked (es : List Entry) (n : Name) :
    FreshName (markChecked es) n ↔ FreshName es n := by
  simp [FreshName, allRows_markChecked]

private theorem indBlockSiblings_markChecked (es : List Entry) (n : Name) :
    indBlockSiblings (markChecked es) n = indBlockSiblings es n := by
  simp [indBlockSiblings, markChecked, List.flatMap_map]

private theorem coneStep_markChecked (es : List Entry) (rows : List Row) (cur : List Name) :
    coneStep (markChecked es) rows cur = coneStep es rows cur := by
  simp [coneStep, indBlockSiblings_markChecked]

private theorem coneIter_markChecked (es : List Entry) (rows : List Row) :
    ∀ k cur, coneIter (markChecked es) rows k cur = coneIter es rows k cur
  | 0, _ => rfl
  | k + 1, cur => by simp [coneIter, coneStep_markChecked, coneIter_markChecked]

private theorem cone_markChecked (sp : List Name) (es : List Entry) (d : Decl) (rs : List Row) :
    cone sp (markChecked es) d rs = cone sp es d rs := by
  simp [cone, logical_markChecked, coneIter_markChecked]

private theorem rowsOf_markChecked (es : List Entry) (d : Decl) (rs : List Row) :
    RowsOf (markChecked es) d rs ↔ RowsOf es d rs := by
  cases d with
  | «axiom» sig u =>
    cases u <;> simp [RowsOf, RowsOfSafeConst, RowsOfSingleFlagged, freshName_markChecked, allRows_markChecked]
  | definition sig v h sf =>
    cases sf <;> simp [RowsOf, RowsOfSafeConst, RowsOfSingleFlagged, freshName_markChecked, allRows_markChecked]
  | «theorem» sig v =>
    simp [RowsOf, RowsOfSafeConst, freshName_markChecked, allRows_markChecked]
  | «opaque» sig v u =>
    cases u <;> simp [RowsOf, RowsOfSafeConst, RowsOfSingleFlagged, freshName_markChecked, allRows_markChecked]
  | quotient sig qk =>
    simp [RowsOf, RowsOfQuot, freshName_markChecked, allRows_markChecked, logical_markChecked]
  | «inductive» np types =>
    simp [RowsOf, logical_markChecked, flaggedNames_markChecked]
  | mutualDefs defs sf =>
    simp [RowsOf, RowsOfMutualFlagged, freshName_markChecked, allRows_markChecked]

private theorem checks_markChecked (sp : List Name) (es : List Entry) (d : Decl) (rs : List Row) :
    Checks sp (markChecked es) d rs ↔ Checks sp es d rs := by
  simp [Checks, cone_markChecked]

private theorem inv_flushed {k : K} (h : Inv k) (hf : k.FlushOK) : Inv k.flushed where
  rows i e hi := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    dsimp only [K.flushed]
    rw [← List.map_take]
    exact (rowsOf_markChecked _ _ _).mpr (h.rows i e₀ he₀)
  checks i e hi _ := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    dsimp only [K.flushed]
    rw [← List.map_take]
    change Checks e₀.spelled (markChecked (k.entries.take i)) e₀.decl e₀.rows
    rw [checks_markChecked]
    cases hc : e₀.checked with
    | true => exact h.checks i e₀ he₀ hc
    | false => exact hf i e₀ he₀ hc
  spelled i e hi := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    exact h.spelled i e₀ he₀
  refsInCone i e hi np types hd hsafe := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    dsimp only [K.flushed]
    rw [← List.map_take]
    change RefsInCone e₀.spelled (markChecked (k.entries.take i)) e₀.decl e₀.rows
    unfold RefsInCone
    rw [cone_markChecked]
    exact h.refsInCone i e₀ he₀ np types hd hsafe
  marks := by
    simpa [K.flushed] using h.marks

theorem inv_step {k c o k'} (h : Inv k) (hs : Step k c o k') : Inv k' := by
  cases hs with
  | other | declareIdentical | rollbackRefused | refusedBefore => exact h
  | declareRefused | flushRefused | refusedInFlush =>
    exact ⟨h.rows, h.checks, h.spelled, h.refsInCone, h.marks⟩
  | @declareNow d sp rs _ _ hsp hrows hchk hrefs =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.rows i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hrows
    · intro i e hi hck
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.checks i e hi hck
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hchk
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        exact h.spelled i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact hsp
    · intro i e hi np types hd hsafe
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.refsInCone i e hi np types hd hsafe
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hrefs np types hd hsafe
    · refine ⟨h.marks.1, fun m hm => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_trans (h.marks.2 m hm) (Nat.le_succ _)
  | @declareDeferred d sp rs _ hni hsp hrows =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.rows i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hrows
    · intro i e hi hck
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.checks i e hi hck
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        cases hck
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        exact h.spelled i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact hsp
    · intro i e hi np types hd hsafe
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.refsInCone i e hi np types hd hsafe
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact False.elim (hni (by dsimp only at hd; rw [hd]; trivial))
    · refine ⟨h.marks.1, fun m hm => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_trans (h.marks.2 m hm) (Nat.le_succ _)
  | flush _ hf | query _ hf _ | refusedAfter _ _ _ hf =>
    exact inv_flushed h hf
  | checkpoint _ hf =>
    have hfl := inv_flushed h hf
    refine ⟨hfl.rows, hfl.checks, hfl.spelled, hfl.refsInCone, ?_, ?_⟩
    · exact List.Pairwise.cons (fun m hm => h.marks.2 m hm) h.marks.1
    · intro m hm
      simp only [K.flushed, List.length_map, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm'
      · exact Nat.le_refl _
      · exact h.marks.2 m hm'
  | @commit m ms _ hf hmk =>
    have hfl := inv_flushed h hf
    refine ⟨hfl.rows, hfl.checks, hfl.spelled, hfl.refsInCone, ?_, ?_⟩
    · have hp := h.marks.1
      rw [hmk] at hp
      exact (List.pairwise_cons.mp hp).2
    · intro m' hm'
      simp only [K.flushed, List.length_map]
      exact h.marks.2 m' (by rw [hmk]; exact List.mem_cons_of_mem _ hm')
  | @rollback m ms hmk =>
    have hmLe : m ≤ k.entries.length := h.marks.2 m (by rw [hmk]; exact List.mem_cons_self ..)
    have hpw := h.marks.1
    rw [hmk] at hpw
    have ⟨hge, hpms⟩ := List.pairwise_cons.mp hpw
    refine ⟨?_, ?_, ?_, ?_, hpms, ?_⟩
    · intro i e hi
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h.rows i e hi
    · intro i e hi hck
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h.checks i e hi hck
    · intro i e hi
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      exact h.spelled i e hi
    · intro i e hi np types hd hsafe
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h.refsInCone i e hi np types hd hsafe
    · intro m' hm'
      rw [List.length_take, Nat.min_eq_left hmLe]
      exact hge m' hm'

/-! ### `extendPred`, `extendPred_rows`, `sound_of_inv`, and `K_sound` -/

private theorem takeWhile_eq_take {α : Type*} (p : α → Bool) :
    ∀ (xs : List α), xs.takeWhile p = xs.take (xs.takeWhile p).length ∧
      ∀ i e, i < (xs.takeWhile p).length → xs[i]? = some e → p e = true
  | List.nil => ⟨rfl, fun _ _ h _ => by cases h⟩
  | x :: xs => by
    cases hx : p x with
    | false =>
      simp [List.takeWhile, hx]
    | true =>
      obtain ⟨ht, hp⟩ := takeWhile_eq_take p xs
      refine ⟨?_, ?_⟩
      · simp only [List.takeWhile, hx, List.length_cons, List.take_succ_cons]
        exact congrArg (x :: ·) ht
      · intro i e hi he
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he; exact hx
        | succ i' =>
          simp only [List.takeWhile, hx, List.length_cons] at hi
          simp only [List.getElem?_cons_succ] at he
          exact hp i' e (Nat.lt_of_succ_lt_succ hi) he

private theorem logical_safe_singleton {before : List Entry} {d : Decl} {sig : Signature} {k : Kind} {sp : List Name}
    {rs : List Row} (h : RowsOfSafeConst before sig k rs) :
    logical ([⟨d, rs, true, sp⟩]) = rs := by
  obtain ⟨_, _, _, rfl⟩ := h
  simp [logical]

private theorem logical_quot_singleton {before : List Entry} {d : Decl} {sig : Signature} {qk : QuotKind} {sp : List Name}
    {rs : List Row} (h : RowsOfQuot before sig qk rs) :
    logical ([⟨d, rs, true, sp⟩]) = rs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  simp [logical]

/-- The predecessor after `d`, built structurally from its rows layout and check evidence
(exported for milestone 5's `trace_sim` and `realizes_step`). -/
noncomputable def extendPred (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : Pred :=
  match d with
  | .axiom _ false => extendAxiom P hP hrows ev
  | .axiom _ true => P
  | .definition _ _ _ .safe => extendDef P hP hrows ev
  | .definition _ _ _ .«unsafe» => P
  | .definition _ _ _ .«partial» => P
  | .theorem _ _ => extendOpaque P hP hrows ev
  | .opaque _ _ false => extendOpaque P hP hrows ev
  | .opaque _ _ true => P
  | .quotient _ _ => extendQuot P hP hrows ev
  | .inductive np types =>
      extendBlock P (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames before) ⟨np, types⟩ rs) hP.symm) hrows) ev hprov
  | .mutualDefs _ _ => P

theorem extendPred_axiom_unsafe (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOf before (.axiom sig true) rs) (ev : CheckEv P (.axiom sig true) rs)
    (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_def_unsafe (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {v : Term} {h : Hints} {rs : List Row}
    (hrows : RowsOf before (.definition sig v h .«unsafe») rs)
    (ev : CheckEv P (.definition sig v h .«unsafe») rs) (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_def_partial (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {v : Term} {h : Hints} {rs : List Row}
    (hrows : RowsOf before (.definition sig v h .«partial») rs)
    (ev : CheckEv P (.definition sig v h .«partial») rs) (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_opaque_unsafe (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {v : Term} {rs : List Row}
    (hrows : RowsOf before (.opaque sig v true) rs) (ev : CheckEv P (.opaque sig v true) rs)
    (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_mutualDefs (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {defs : List MutualDef} {sf : Safety} {rs : List Row}
    (hrows : RowsOf before (.mutualDefs defs sf) rs) (ev : CheckEv P (.mutualDefs defs sf) rs)
    (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} {sp : List Name}
    (hrows : RowsOf before d rs) (ev : CheckEv P d rs) (hprov : P.Provenance) :
    (extendPred P hP hrows ev hprov).rows = P.rows ++ logical ([⟨d, rs, true, sp⟩]) := by
  cases d with
  | «axiom» sig u =>
    cases u with
    | false =>
      rw [logical_safe_singleton hrows]
      rfl
    | true =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
  | definition sig v hints sf =>
    cases sf with
    | safe =>
      rw [logical_safe_singleton hrows]
      rfl
    | «unsafe» =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
    | «partial» =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
  | «theorem» sig v =>
    rw [logical_safe_singleton hrows]
    rfl
  | «opaque» sig v u =>
    cases u with
    | false =>
      rw [logical_safe_singleton hrows]
      rfl
    | true =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
  | quotient sig qk =>
    rw [logical_quot_singleton hrows]
    exact extendQuot_rows P hP hrows ev
  | «inductive» np types =>
    have hlog : logical ([⟨.inductive np types, rs, true, sp⟩]) =
        rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) := by
      simp [logical]
    rw [hlog]
    exact extendBlock_rows P
      (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames before) ⟨np, types⟩ rs) hP.symm) hrows)
      ev hprov
  | mutualDefs defs sf =>
    rw [logical_mutual_flagged hrows, List.append_nil]
    rfl

theorem extendPred_provenance (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : (extendPred P hP hrows ev hprov).Provenance := by
  cases d with
  | «axiom» sig u =>
    cases u with
    | false =>
      refine provenance_ext (P := P) (P' := extendAxiom P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocConst_extends (.axiom ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | true => exact hprov
  | definition sig v hints sf =>
    cases sf with
    | safe =>
      refine provenance_ext (P := P) (P' := extendDef P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocConst_extends (.def ev.A (Classical.choose (ev.valOk v rfl))) sig.name
          (fresh_of_rowsOfSafeConst P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | «unsafe» => exact hprov
    | «partial» => exact hprov
  | «theorem» sig v =>
    refine provenance_ext (P := P) (P' := extendOpaque P hP hrows ev)
      (Metalean.Env.Prefix.step .refl)
      (P.ρ.snocConst_extends (.opaque ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows))
      (fun r hr => List.mem_append_left rs hr) ?_ hprov
    intro ι η' hnot _
    cases η' with
    | there η₀ => exact False.elim (hnot η₀ rfl)
  | «opaque» sig v u =>
    cases u with
    | false =>
      refine provenance_ext (P := P) (P' := extendOpaque P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocConst_extends (.opaque ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | true => exact hprov
  | quotient sig qk =>
    cases qk with
    | type =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocQuotTy_extends (quotEqHead P hP hrows) sig.name (quotFresh P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | ctor =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        Metalean.Env.Prefix.refl
        (P.ρ.addCoord_extends sig.name (.quotMk (quotFamHead P hP hrows (by decide)))
          (quotFresh P hP hrows) (quotRoleFresh_ctor P hP hrows) (quotSeedPriv_ctor P hP hrows))
        (fun r hr => List.mem_append_left rs hr)
        (fun η' hnot _ => False.elim (hnot η' rfl)) hprov
    | lift =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        Metalean.Env.Prefix.refl
        (P.ρ.addCoord_extends sig.name (.quotLift (quotFamHead P hP hrows (by decide)))
          (quotFresh P hP hrows) (quotRoleFresh_lift P hP hrows) (quotSeedPriv_lift P hP hrows))
        (fun r hr => List.mem_append_left rs hr)
        (fun η' hnot _ => False.elim (hnot η' rfl)) hprov
    | ind =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        Metalean.Env.Prefix.refl
        (P.ρ.addCoord_extends sig.name (.quotInd (quotFamHead P hP hrows (by decide)))
          (quotFresh P hP hrows) (quotRoleFresh_ind P hP hrows) (quotSeedPriv_ind P hP hrows))
        (fun r hr => List.mem_append_left rs hr)
        (fun η' hnot _ => False.elim (hnot η' rfl)) hprov
  | «inductive» np types =>
    exact provenance_block P
      (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames before) ⟨np, types⟩ rs) hP.symm) hrows)
      ev hprov
  | mutualDefs defs sf => exact hprov

/-! ### Reference closure of denoted prefixes and cones -/

private theorem coneIter_succ' (before : List Entry) (rows : List Row) (n : Nat) (cur : List Name) :
    coneIter before rows (n + 1) cur = coneStep before rows (coneIter before rows n cur) := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => exact ih (coneStep before rows cur)

private theorem mem_coneStep {before : List Entry} {rows : List Row} {cur : List Name} {y : Name} :
    y ∈ coneStep before rows cur ↔
      y ∈ cur ∨ ∃ r ∈ rows, r.name ∈ cur ∧ y ∈ r.refs ++ indBlockSiblings before r.name := by
  unfold coneStep
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, hr, hy⟩
    by_cases hk : cur.contains r.name = true
    · rw [ite_eq_left hk] at hy
      exact ⟨r, hr, List.contains_iff_mem.mp hk, hy⟩
    · rw [ite_eq_right hk] at hy
      cases hy
  · rintro ⟨r, hr, hk, hy⟩
    exact ⟨r, hr, by rw [ite_eq_left (List.contains_iff_mem.mpr hk)]; exact hy⟩

private theorem filter_len_le_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at ha ⊢ <;> omega

private theorem imp_of_filter_len_eq {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true)
    (heq : (l.filter p).length = (l.filter q).length) :
    ∀ x ∈ l, q x = true → p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : ∀ x ∈ l, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hle := filter_len_le_of_imp h'
    have ha := h a (List.mem_cons_self ..)
    intro x hx hqx
    cases hp : p a <;> cases hq : q a
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte] at heq
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hq] at hqx; cases hqx
      · exact ih h' heq x hx hqx
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at heq
      omega
    · rw [hp, hq] at ha; cases ha rfl
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons] at heq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih h' (by omega) x hx hqx

private theorem coneIter_stable_or_mu (before : List Entry) (rows : List Row) (cur : List Name) :
    ∀ n, (∀ y ∈ coneStep before rows (coneIter before rows n cur), y ∈ coneIter before rows n cur) ∨
      n + 1 ≤ (rows.filter fun r => (coneIter before rows n cur).contains r.name).length
  | 0 => by
    dsimp [coneIter]
    by_cases h0 : (rows.filter fun r => cur.contains r.name).length = 0
    · left
      intro y hy
      rcases mem_coneStep.mp hy with hy | ⟨r, hr, hk, _⟩
      · exact hy
      · exfalso
        have hpos : 0 < (rows.filter fun r => cur.contains r.name).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hr, List.contains_iff_mem.mpr hk⟩)
        omega
    · right; omega
  | n + 1 => by
    rw [coneIter_succ']
    rcases coneIter_stable_or_mu before rows cur n with hs | hμ
    · left
      intro y hy
      rcases mem_coneStep.mp hy with hy | ⟨r, hr, hk, hgen⟩
      · exact hy
      · exact mem_coneStep.mpr (Or.inr ⟨r, hr, hs _ hk, hgen⟩)
    · have hsub : ∀ z ∈ coneIter before rows n cur,
          z ∈ coneStep before rows (coneIter before rows n cur) :=
        fun _ hz => List.mem_append_left _ hz
      have hle : (rows.filter fun r => (coneIter before rows n cur).contains r.name).length ≤
          (rows.filter fun r => (coneStep before rows (coneIter before rows n cur)).contains r.name).length :=
        filter_len_le_of_imp fun _ _ hx =>
          List.contains_iff_mem.mpr (hsub _ (List.contains_iff_mem.mp hx))
      by_cases heq :
          (rows.filter fun r => (coneStep before rows (coneIter before rows n cur)).contains r.name).length =
          (rows.filter fun r => (coneIter before rows n cur).contains r.name).length
      · left
        have himp := imp_of_filter_len_eq
          (l := rows)
          (p := fun r => (coneIter before rows n cur).contains r.name)
          (q := fun r => (coneStep before rows (coneIter before rows n cur)).contains r.name)
          (fun _ _ hx => List.contains_iff_mem.mpr (hsub _ (List.contains_iff_mem.mp hx)))
          heq.symm
        intro y hy
        rcases mem_coneStep.mp hy with hy | ⟨r, hr, hk, hgen⟩
        · exact hy
        · have hkc : r.name ∈ coneIter before rows n cur :=
            List.contains_iff_mem.mp (himp r hr (List.contains_iff_mem.mpr hk))
          exact mem_coneStep.mpr (Or.inr ⟨r, hr, hkc, hgen⟩)
      · right; omega

private theorem cone_refs_mem {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r r' : Row} (hr : r ∈ cone sp before d rs) (href : r'.name ∈ r.refs)
    (hr' : r' ∈ logical before) : r' ∈ cone sp before d rs := by
  unfold cone at hr ⊢
  obtain ⟨hrL, hrC⟩ := List.mem_filter.mp hr
  have hrMem : r.name ∈ coneIter before (logical before) (logical before).length
      (d.mentions ++ sp ++ rs.flatMap Row.refs) := List.contains_iff_mem.mp hrC
  refine List.mem_filter.mpr ⟨hr', List.contains_iff_mem.mpr ?_⟩
  rcases coneIter_stable_or_mu before (logical before) (d.mentions ++ sp ++ rs.flatMap Row.refs)
      (logical before).length with hs | hμ
  · exact hs r'.name (mem_coneStep.mpr (Or.inr ⟨r, hrL, hrMem, List.mem_append_left _ href⟩))
  · have := List.length_filter_le (fun r =>
      (coneIter before (logical before) (logical before).length
        (d.mentions ++ sp ++ rs.flatMap Row.refs)).contains r.name) (logical before)
    omega

theorem reads_mentions_in_dom {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {R : Metalean.HeadRuleSet ζ}
    {pre : Quiver.Hom Metalean.Checker.Value.punitEnv.as E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : Nat → Option (Metalean.Var n)}
    {t : Term} {e : Metalean.Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ φ t e) :
    ∀ name ∈ t.mentions, ∃ rc, ρ.coord name = some rc := by
  induction hr with
  | bound _ | free _ | sort _ | natLit _ | strLit _ =>
    intro _ hm; cases hm
  | const _ hhead =>
    intro name hm
    simp only [Term.mentions, List.mem_singleton] at hm
    subst hm
    unfold Roles.head at hhead
    cases hc : ρ.coord _ with
    | none => simp [hc] at hhead
    | some rc => exact ⟨rc, rfl⟩
  | app _ _ ihf iha =>
    intro name hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ihf name hm
    · exact iha name hm
  | lam _ _ ihd ihb =>
    intro name hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ihd name hm
    · exact ihb name hm
  | pi _ _ ihd ihb =>
    intro name hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ihd name hm
    · exact ihb name hm
  | letE _ _ _ iht ihv ihb =>
    intro name hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact iht name hm
      · exact ihv name hm
    · exact ihb name hm
  | proj hco _ _ _ _ _ _ _ _ ihs =>
    intro name hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, hco⟩
    · exact ihs name hm

private theorem rowsOf_former_all_mem {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) {r : Row} (hr : r ∈ rs) (huns : r.unsafeFlag = false)
    {np ni ctors rec refl nst all res idx}
    (hk : r.kind = .former np ni ctors rec refl nst all res idx) :
    ∀ n ∈ all, ∃ r' ∈ rs, r'.name = n ∧ r'.unsafeFlag = false ∧ r'.partialFlag = false := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; cases hk
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    cases hk
  | «inductive» np' types =>
    obtain ⟨nst', hs⟩ := h.shape
    have hallEq : all = types.map (·.sig.name) := by
      rcases hs.cases hr with ⟨_, _, _, _, _, _, hk'⟩ | ⟨_, _, _, _, _, hk'⟩ |
          ⟨_, _, _, _, _, _, _, _, hk'⟩
      · rw [hk] at hk'; injection hk'
      · rw [hk] at hk'; cases hk'
      · rw [hk] at hk'; cases hk'
    have hSafeAll : ∀ x ∈ rs, x.unsafeFlag = false ∧ x.partialFlag = false := by
      obtain ⟨_, _, hl⟩ := h
      split at hl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hflags, _⟩ := hl
        have := (hflags r hr).1
        rw [huns] at this; cases this
      · obtain ⟨_, hlay⟩ := hl
        exact hlay.2.2.2.2.2.2.2.2.1
    intro n hn
    rw [hallEq] at hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    obtain ⟨k, hkLt, rfl⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨r', hr'get, hsig', _⟩ := hs.formers ⟨k, hkLt⟩
    have hr' : r' ∈ rs := List.mem_of_getElem? hr'get
    obtain ⟨hu', hp'⟩ := hSafeAll r' hr'
    exact ⟨r', hr', hsig'.1.symm, hu', hp'⟩

/-- Every constructor name listed in a safe former row installed by `RowsOf` is installed as a
safe row in the same entry `rs`. -/
theorem rowsOf_former_ctors_mem {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) {r : Row} (hr : r ∈ rs) (huns : r.unsafeFlag = false)
    {np ni ctors rec refl nst all res idx}
    (hk : r.kind = .former np ni ctors rec refl nst all res idx) :
    ∀ n ∈ ctors, ∃ r' ∈ rs, r'.name = n ∧ r'.unsafeFlag = false ∧ r'.partialFlag = false := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; cases hk
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    cases hk
  | «inductive» np' types =>
    obtain ⟨nst', hs⟩ := h.shape
    have hSafeAll : ∀ x ∈ rs, x.unsafeFlag = false ∧ x.partialFlag = false := by
      obtain ⟨_, _, hl⟩ := h
      split at hl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hflags, _⟩ := hl
        have := (hflags r hr).1
        rw [huns] at this; cases this
      · obtain ⟨_, hlay⟩ := hl
        exact hlay.2.2.2.2.2.2.2.2.1
    obtain ⟨t, ht, hctorsEq⟩ : ∃ t ∈ types, ctors = t.ctors.map (·.sig.name) := by
      rcases hs.cases hr with ⟨s, _, _, _, _, _, hk'⟩ | ⟨_, _, _, _, _, hk'⟩ |
          ⟨_, _, _, _, _, _, _, _, hk'⟩
      · rw [hk] at hk'; injection hk' with _ _ hct
        exact ⟨types[s], List.getElem_mem s.isLt, hct⟩
      · rw [hk] at hk'; cases hk'
      · rw [hk] at hk'; cases hk'
    intro n hn
    rw [hctorsEq] at hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    have hmemFlat : (t, c) ∈ types.flatMap (fun i => i.ctors.map (i, ·)) :=
      List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    have hexCtor : ∃ r' ∈ (rs.drop types.length).take (totalCtorsT ⟨np', types⟩),
        SigEq c.sig r' ∧ r'.kind = .ctor t.sig.name np' c.fields := by
      have aux : ∀ {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β},
          List.Forall₂ P xs ys → ∀ a ∈ xs, ∃ b ∈ ys, P a b := by
        intro α β P xs ys hf
        induction hf with
        | nil => intro _ ha; cases ha
        | cons hxy _ ih =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨_, List.mem_cons_self, hxy⟩
          · obtain ⟨b, hb, hp⟩ := ih a ha'
            exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩
      exact aux hs.ctors (t, c) hmemFlat
    obtain ⟨r', hr'Sub, hsig', _⟩ := hexCtor
    have hr' : r' ∈ rs := List.mem_of_mem_drop (List.mem_of_mem_take hr'Sub)
    obtain ⟨hu', hp'⟩ := hSafeAll r' hr'
    exact ⟨r', hr', hsig'.1.symm, hu', hp'⟩

/-- Every row installed by `RowsOf` passes `ReservedOK` against some predecessor row list. -/
theorem rowsOf_reservedOK_any {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) : ∀ r ∈ rs, ∃ rows, ReservedOK rows r := by
  intro r hr
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
  | «theorem» sig v =>
    obtain ⟨_, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, hres, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, hres⟩
  | «inductive» np types => exact ⟨_, BlockRows.reservedOK h r hr⟩
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, hall, rfl⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, (hall m hm).2.2⟩

private theorem step_mkStr1_eq_mkStr1 (a b : String) :
    (Lean.Name.mkStr1 a = Lean.Name.mkStr1 b) = (a = b) := by simp [Lean.Name.mkStr1]
private theorem step_mkStr1_eq_mkStr2 (a c d : String) :
    (Lean.Name.mkStr1 a = Lean.Name.mkStr2 c d) = False := by simp [Lean.Name.mkStr1, Lean.Name.mkStr2]
private theorem step_mkStr2_eq_mkStr1 (a c d : String) :
    (Lean.Name.mkStr2 c d = Lean.Name.mkStr1 a) = False := by simp [Lean.Name.mkStr1, Lean.Name.mkStr2]
private theorem step_mkStr2_eq_mkStr2 (a b c d : String) :
    (Lean.Name.mkStr2 a b = Lean.Name.mkStr2 c d) = (a = c ∧ b = d) := by
  simp [Lean.Name.mkStr2]

/-- In any `Model.Inv k`, an installed row named in `natLitNames` or `Bool`/`Bool.false`/`Bool.true`
is necessarily safe (`r.unsafeFlag = false ∧ r.partialFlag = false`). -/
theorem Inv.safe_of_nat_bool {k : K} (hinv : Inv k) {r : Row} (hr : r ∈ allRows k.entries)
    (hnm : r.name ∈ ([`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.false, `Bool.true] : List Name)) :
    r.unsafeFlag = false ∧ r.partialFlag = false := by
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
  obtain ⟨_, hres⟩ := rowsOf_reservedOK_any (hinv.rows i e (by rw [List.getElem?_eq_getElem hi, heq])) r hre
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  unfold ReservedOK at hres
  rcases hnm with h | h | h | h | h | h <;>
    (rw [h] at hres
     simp only [step_mkStr1_eq_mkStr1, step_mkStr1_eq_mkStr2, step_mkStr2_eq_mkStr1,
       step_mkStr2_eq_mkStr2, String.reduceEq, and_false, and_self, ↓reduceIte] at hres
     exact ⟨hres.1, hres.2.1⟩)

/-- In any `Model.Inv k`, an entry containing `` `Nat `` also contains safe rows for
`` `Nat.zero `` and `` `Nat.succ ``. -/
theorem Inv.nat_ctors_same_entry {k : K} (hinv : Inv k) {i : Nat} {e : Entry}
    (he : k.entries[i]? = some e) {r : Row} (hr : r ∈ e.rows) (hnm : r.name = `Nat) :
    (∃ rz ∈ e.rows, rz.name = `Nat.zero ∧ rz.unsafeFlag = false ∧ rz.partialFlag = false) ∧
    (∃ rs ∈ e.rows, rs.name = `Nat.succ ∧ rs.unsafeFlag = false ∧ rs.partialFlag = false) := by
  have hrows := hinv.rows i e he
  obtain ⟨_, hres⟩ := rowsOf_reservedOK_any hrows r hr
  unfold ReservedOK at hres
  rw [hnm] at hres
  simp only [step_mkStr1_eq_mkStr1, step_mkStr1_eq_mkStr2, String.reduceEq, ↓reduceIte] at hres
  obtain ⟨hu, _, _, ⟨rec, refl, res, idx, hk⟩, _⟩ := hres
  have hct := rowsOf_former_ctors_mem hrows hr hu hk
  obtain ⟨rz, hrz, hzn, hzu, hzp⟩ := hct `Nat.zero (by simp)
  obtain ⟨rs, hrs, hsn, hsu, hsp⟩ := hct `Nat.succ (by simp)
  exact ⟨⟨rz, hrz, hzn, hzu, hzp⟩, ⟨rs, hrs, hsn, hsu, hsp⟩⟩

/-- In any `Model.Inv k`, an entry containing `` `Bool `` also contains safe rows for
`` `Bool.true `` and `` `Bool.false ``. -/
theorem Inv.bool_ctors_same_entry {k : K} (hinv : Inv k) {i : Nat} {e : Entry}
    (he : k.entries[i]? = some e) {r : Row} (hr : r ∈ e.rows) (hnm : r.name = `Bool) :
    (∃ rt ∈ e.rows, rt.name = `Bool.true ∧ rt.unsafeFlag = false ∧ rt.partialFlag = false) ∧
    (∃ rf ∈ e.rows, rf.name = `Bool.false ∧ rf.unsafeFlag = false ∧ rf.partialFlag = false) := by
  have hrows := hinv.rows i e he
  obtain ⟨_, hres⟩ := rowsOf_reservedOK_any hrows r hr
  unfold ReservedOK at hres
  rw [hnm] at hres
  simp only [step_mkStr1_eq_mkStr1, step_mkStr1_eq_mkStr2, String.reduceEq, ↓reduceIte] at hres
  obtain ⟨hu, _, _, ⟨rec, refl, res, idx, hk⟩, _⟩ := hres
  have hct := rowsOf_former_ctors_mem hrows hr hu hk
  obtain ⟨rt, hrt, htn, htu, htp⟩ := hct `Bool.true (by simp)
  obtain ⟨rf, hrf, hfn, hfu, hfp⟩ := hct `Bool.false (by simp)
  exact ⟨⟨rt, hrt, htn, htu, htp⟩, ⟨rf, hrf, hfn, hfu, hfp⟩⟩

private theorem rowsOf_quot_hasEq {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) {r : Row} (hr : r ∈ rs) {qk fam eqName}
    (hk : r.kind = .quotient qk fam eqName) :
    HasCanonicalEqAt eqName (logical before) := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h; simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «inductive» np' types =>
    exact absurd hk (h.not_quotient r hr qk fam eqName)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    cases hk
  | quotient sig qk' =>
    obtain ⟨fam', mkName, eqName', _, _, _, _, hEq, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    injection hk with _ _ heq
    exact heq ▸ hEq

/-- Every row in a denoted prefix `logical es = P.rows` has all its `Row.refs` resolved inside
`logical es`, across all seven row kinds. -/
theorem rowRefsClosed_of_pred {es : List Entry} (P : Pred) (hP : P.rows = logical es)
    (hrows : ∀ (j : Nat) (e : Entry), es[j]? = some e → RowsOf (es.take j) e.decl e.rows) :
    RowRefsClosed (logical es) := by
  have ofDom : ∀ n, (∃ rc, P.ρ.coord n = some rc) → ∃ r' ∈ logical es, r'.name = n := by
    intro n hdom
    have hmem : n ∈ (logical es).map (·.name) := hP ▸ (P.denotes.dom n).mp hdom
    exact List.mem_map.mp hmem
  intro r hr n hn
  have hrP : r ∈ P.rows := hP ▸ hr
  obtain ⟨huns, hpar⟩ := P.denotes.safe r hrP
  obtain ⟨rc, hnd, ty₀, u, hco, htyRd, _, _, _, hdef, hform, hctor, hrec, hquot⟩ :=
    P.denotes.reads r hrP
  rcases List.mem_append.mp hn with hn | hn
  · exact ofDom n (reads_mentions_in_dom htyRd n hn)
  · cases hk : r.kind with
    | «axiom» | «opaque» =>
      rw [hk] at hn; cases hn
    | definition v hints =>
      rw [hk] at hn
      obtain ⟨v₀, hvRd, _⟩ := hdef v hints hk huns hpar
      exact ofDom n (reads_mentions_in_dom hvRd n hn)
    | former np ni ctors rec refl nst all res idx =>
      rw [hk] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨ι, η, sSort, dec, _, _, _, _, _, ⟨hct, hctors⟩, _⟩ :=
          hform np ni ctors rec refl nst all res idx hk
        obtain ⟨k, hkLt, rfl⟩ := List.mem_iff_getElem.mp hn
        exact ofDom _ ⟨_, hctors k hkLt⟩
      · obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
        obtain ⟨r', hr', hr'n, hu', hp'⟩ :=
          rowsOf_former_all_mem (hrows j e hj) hre huns hk n hn
        exact ⟨r', List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, hr'⟩, by simp [hu', hp']⟩,
          hr'n⟩
    | ctor ind np nf =>
      rw [hk] at hn
      simp only [Kind.refs, List.mem_singleton] at hn
      subst hn
      obtain ⟨_, _, _, _, _, hcoInd, _⟩ := hctor n np nf hk
      exact ofDom n ⟨_, hcoInd⟩
    | recursor np ni nm nmin rules k ind =>
      rw [hk] at hn
      obtain ⟨ι, η, sSort, dec, hpsLen, _, _, hcoInd, _, _, _, _, _, hrules⟩ :=
        hrec np ni nm nmin rules k ind hk
      rcases List.mem_cons.mp hn with rfl | hn
      · cases sSort with
        | inl s => exact ofDom n ⟨_, hcoInd⟩
        | inr a => exact ofDom n ⟨_, hcoInd⟩
      · obtain ⟨rl, hrl, hmem⟩ := List.mem_flatMap.mp hn
        obtain ⟨c, rhs₀, _, hcoCtor, hrhsRd, _⟩ := hrules rl hrl
        rcases List.mem_cons.mp hmem with rfl | hmem
        · cases sSort with
          | inl s => exact ofDom rl.ctor ⟨_, hcoCtor⟩
          | inr a => exact ofDom rl.ctor ⟨_, hcoCtor.1⟩
        · exact ofDom n (reads_mentions_in_dom hrhsRd n hmem)
    | quotient q fam eqName =>
      rw [hk] at hn
      simp only [Kind.refs, List.mem_cons, List.not_mem_nil, or_false] at hn
      obtain ⟨η, hqTy, hqMk, hqLift, hqInd⟩ := hquot q fam eqName hk
      rcases hn with rfl | rfl
      · cases q with
        | type =>
          obtain ⟨eq', hk'⟩ := (P.denotes.quotName r hrP η).1 (hqTy rfl ▸ hco)
          rw [hk] at hk'; injection hk' with _ hfam _
          exact ⟨r, hr, hfam.symm⟩
        | ctor =>
          obtain ⟨fam', eq', hk', hcoFam⟩ := (P.denotes.quotName r hrP η).2.1 (hqMk rfl ▸ hco)
          rw [hk] at hk'; injection hk' with _ hfam _
          exact ofDom n ⟨_, hfam ▸ hcoFam⟩
        | lift =>
          obtain ⟨fam', eq', hk', hcoFam⟩ := (P.denotes.quotName r hrP η).2.2.1 (hqLift rfl ▸ hco)
          rw [hk] at hk'; injection hk' with _ hfam _
          exact ofDom n ⟨_, hfam ▸ hcoFam⟩
        | ind =>
          obtain ⟨fam', eq', hk', hcoFam⟩ := (P.denotes.quotName r hrP η).2.2.2 (hqInd rfl ▸ hco)
          rw [hk] at hk'; injection hk' with _ hfam _
          exact ofDom n ⟨_, hfam ▸ hcoFam⟩
      · obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
        obtain ⟨rEq, _, hrEq, _, hrEqName, _⟩ := rowsOf_quot_hasEq (hrows j e hj) hre hk
        refine ⟨rEq, ?_, hrEqName⟩
        obtain ⟨hrEqA, hrEqSafe⟩ := List.mem_filter.mp hrEq
        obtain ⟨e₀, he₀, hrEqE⟩ := List.mem_flatMap.mp hrEqA
        exact List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨e₀, List.mem_of_mem_take he₀, hrEqE⟩, hrEqSafe⟩

/-- Every dependency cone inside a denoted prefix `logical es = P.rows` is reference-closed. -/
theorem rowRefsClosed_cone_of_pred {sp : List Name} {es : List Entry} {d : Decl} {rs : List Row}
    (P : Pred) (hP : P.rows = logical es)
    (hrows : ∀ (j : Nat) (e : Entry), es[j]? = some e → RowsOf (es.take j) e.decl e.rows) :
    RowRefsClosed (cone sp es d rs) := by
  intro r hr n hn
  obtain ⟨r', hr'L, hr'n⟩ :=
    rowRefsClosed_of_pred P hP hrows r ((cone_sublist sp es d rs).subset hr) n hn
  exact ⟨r', cone_refs_mem hr (hr'n ▸ hn) hr'L, hr'n⟩

theorem Inv.rows_take {k : K} (h : Inv k) (i : Nat) :
    ∀ (j : Nat) (e : Entry), (k.entries.take i)[j]? = some e →
      RowsOf ((k.entries.take i).take j) e.decl e.rows := by
  intro j e hj
  have hjLt : j < (k.entries.take i).length := (List.getElem?_eq_some_iff.mp hj).1
  have hji : j < i := by simp only [List.length_take] at hjLt; omega
  rw [List.getElem?_take_of_lt hji] at hj
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hji)]
  exact h.rows j e hj

theorem sound_of_inv {k : K} (h : Inv k) : Sound k := by
  obtain ⟨htake, hchkAll⟩ := takeWhile_eq_take (·.checked) k.entries
  let j := (k.entries.takeWhile (·.checked)).length
  have hjLe : j ≤ k.entries.length := by
    have : (k.entries.takeWhile (·.checked)).Sublist k.entries := List.takeWhile_sublist _
    exact this.length_le
  suffices hstep : ∀ i, i ≤ j → ∃ P : Pred, P.rows = logical (k.entries.take i) ∧ P.Provenance by
    obtain ⟨P, hP, _⟩ := hstep j (Nat.le_refl _)
    exact ⟨P, by rw [hP]; exact congrArg logical htake.symm⟩
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨Pred.seed, rfl, provenance_seed⟩
  | succ i ih =>
    intro hiLe
    have hiLt : i < j := hiLe
    have hiLen : i < k.entries.length := Nat.lt_of_lt_of_le hiLt hjLe
    obtain ⟨P, hP, hprov⟩ := ih (Nat.le_of_lt hiLt)
    let e := k.entries[i]
    have he : k.entries[i]? = some e := List.getElem?_eq_getElem hiLen
    have hck : e.checked = true := hchkAll i e hiLt he
    have hrows : RowsOf (k.entries.take i) e.decl e.rows := h.rows i e he
    have hchk : Checks e.spelled (k.entries.take i) e.decl e.rows := h.checks i e he hck
    have hhosts : Hosts P .id (cone e.spelled (k.entries.take i) e.decl e.rows) := by
      intro r hr
      rw [Row.rename_id, hP]
      exact (cone_sublist e.spelled (k.entries.take i) e.decl e.rows).subset hr
    have hclosed : RowRefsClosed (cone e.spelled (k.entries.take i) e.decl e.rows) :=
      rowRefsClosed_cone_of_pred P hP (h.rows_take i)
    have ⟨ev'⟩ := hchk hclosed P .id hhosts (RecStable.id e.rows)
    have hmapRows : e.rows.map (·.rename .id) = e.rows :=
      (List.map_congr_left fun r _ => r.rename_id).trans (List.map_id e.rows)
    have ev : CheckEv P e.decl e.rows := by
      rw [Decl.rename_id, hmapRows] at ev'
      exact ev'
    have htakeSucc : k.entries.take (i + 1) = k.entries.take i ++ ([e]) := by
      simp [List.take_add_one, he]
    refine ⟨extendPred P hP hrows ev hprov, ?_, extendPred_provenance P hP hrows ev hprov⟩
    rw [htakeSucc, logical_append, ← hP]
    have hlogE : logical ([e]) = logical ([⟨e.decl, e.rows, true, e.spelled⟩]) := by
      cases e; rfl
    rw [hlogE]
    exact extendPred_rows P hP hrows ev hprov

/-- Whatever the kernel accepted is derivable in the calculus from the declared safe axioms. -/
theorem K_sound {k : K} (h : Inv k) :
    ∃ P : Pred, P.rows = logical (checkedPrefix k.entries) :=
  sound_of_inv h

end Model

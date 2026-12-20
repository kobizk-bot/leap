import Layered.Stateful.Rep

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Terms Layered.Check Layered.Sim
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Stateful

private def recursorNativeDependencies (known : nbe.Known) : List (Option U32) :=
  [known.nat, known.nat_zero, known.nat_succ, known.bool_true, known.bool_false]

private def recursorStringDependencies (known : nbe.Known) : List (Option U32) :=
  [known.string_of_list, known.list_nil, known.char_]

private def recursorCharacterDependencies (known : nbe.Known) : List (Option U32) :=
  [known.list_cons, known.char_of_nat]

/-- A name emitted by the expression worklist, including the names added for string nodes. -/
private def DependencyTermName (t : term.Terms) (known : nbe.Known) (root target : U32) : Prop :=
  MentionsName t root target ∨
    ∃ node lit, NodeBelow (termCell t.scope) root node ∧
      termCell t.scope node.val = some (.Str lit) ∧
      (some target ∈ recursorStringDependencies known ∨
        (some target ∈ recursorCharacterDependencies known ∧
          ∃ text, scope_backend.Storage.str_literal t.scope node = .ok text ∧
            core.str.Str.is_empty text = .ok false))

/-- A name that can be emitted while expanding a dequeued declaration. -/
private def DependencyRowName (s : parse.Input) (known : nbe.Known)
    (raw : env.Decl) (target : U32) : Prop :=
  (∃ e ∈ declRoots raw, DependencyTermName s.t known e target) ∨
    target ∈ declMeta raw ∨
    ∃ q, raw.kind = .Quot q ∧
      (quotient.prerequisite_of s (toStr "Eq") = .ok (some target) ∨
        ((q = "lift" ∨ q = "ind") ∧
          quotient.prerequisite_of s (toStr "Quot.mk") = .ok (some target)))

/-- The names directly resolved before the traversal starts. -/
private def DirectNativeOrRec (known : nbe.Known) (recs : Slice env.Decl) (n : U32) : Prop :=
  some n ∈ recursorNativeDependencies known ∨ n ∈ recs.val.map (·.name)

/-- The dependency check can resolve a generated name only from a listed target or by expanding
a row dequeued from the formers' and constructors' worklist. -/
private def RecursorDependencyWalkSound : Prop :=
  ∀ {s : parse.Input} {rows : U32 → Option env.Decl} {known : nbe.Known}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : Slice env.Decl}
    {P : U32 → Prop},
    RepPhysFailed s rows →
    (∀ i ∈ inds.val, P i.d.name) →
    (∀ c ∈ ctors.val, P c.d.name) →
    (∀ n raw m, P n → rows n = some raw → DependencyRowName s known raw m → P m) →
    inductive.dependencies.check s known inds ctors recs = .ok (.Ok ()) →
    ∀ d ∈ recs.val, ∀ e ∈ d.ty :: (match d.kind with
      | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
      | _ => []), ∀ n, DependencyTermName s.t known e n → DirectNativeOrRec known recs n ∨ P n

end Layered.Stateful

namespace Layered.Stateful

/-! ### Name sets and the count of missing names -/

open Layered.Check (setMem fmLook hs_insert hs_remove hm_insert lawfulEq_u32)
open Leap.Refinement.Fixpoint

private abbrev NameSet := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private def keysOf (s : NameSet) : List U32 := s.map.contents.entries.map Prod.fst

private theorem mem_keysOf {s : NameSet} {k : U32} : setMem s k = true ↔ k ∈ keysOf s := by
  unfold setMem fmLook keysOf
  rw [Option.isSome_map, List.find?_isSome, List.mem_map]
  constructor
  · rintro ⟨p, hp, hk⟩; exact ⟨p, hp, by simpa using hk⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by simp⟩

/-- The number of names in a set. -/
private def card (s : NameSet) : Nat := s.map.contents.entries.length

private theorem card_eq (s : NameSet) : card s = (keysOf s).toFinset.card := by
  rw [card, keysOf, List.toFinset_card_of_nodup s.map.contents.unique, List.length_map]

private theorem card_update {s s' : NameSet} {k : U32} (v : Bool)
    (h : ∀ q, setMem s' q = Function.update (setMem s) k v q) :
    (keysOf s').toFinset = if v then insert k (keysOf s).toFinset else (keysOf s).toFinset.erase k := by
  ext q
  rw [List.mem_toFinset, ← mem_keysOf, h]
  by_cases hq : q = k
  · subst hq; cases v <;> simp
  · cases v <;> simp [hq, ← mem_keysOf]

private theorem ins_spec {s s' : NameSet} {k : U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher s k = Result.ok (b, s')) :
    b = !setMem s k ∧ (∀ q, setMem s' q = true ↔ q = k ∨ setMem s q = true) ∧
      card s' = card s + (if b then 1 else 0) := by
  have hm := hs_insert _ _ _ lawfulEq_u32 h
  have hb : b = !setMem s k := by
    unfold std.collections.hash.set.HashSet.insert at h
    obtain ⟨⟨old, m1⟩, hm1, h⟩ := bind_eq_ok h
    have hold := (hm_insert _ _ _ lawfulEq_u32 hm1).2
    have := (Prod.mk.inj (Result.ok_injective h)).1
    subst this hold
    simp [setMem]
  refine ⟨hb, fun q => ?_, ?_⟩
  · rw [hm]
    by_cases hq : q = k
    · subst hq; simp
    · simp [hq]
  · rw [card_eq, card_eq, card_update (s := s) (s' := s') (k := k) true (fun q => by rw [hm])]
    subst hb
    cases hk : setMem s k
    · have : k ∉ (keysOf s).toFinset := by simpa [← mem_keysOf] using hk
      simp [this]
    · have : k ∈ (keysOf s).toFinset := by simpa [← mem_keysOf] using hk
      simp [this]

private theorem rem_spec {s s' : NameSet} {k : U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.remove core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 s k = Result.ok (b, s')) :
    b = setMem s k ∧ (∀ q, setMem s' q = true ↔ q ≠ k ∧ setMem s q = true) ∧
      card s' + (if b then 1 else 0) = card s := by
  obtain ⟨hm, hb⟩ := hs_remove _ _ _ lawfulEq_u32 h
  refine ⟨hb, fun q => ?_, ?_⟩
  · rw [hm]
    by_cases hq : q = k
    · subst hq; simp
    · simp [hq]
  · rw [card_eq, card_eq, card_update (s := s) (s' := s') (k := k) false (fun q => by rw [hm])]
    subst hb
    cases hk : setMem s k
    · have : k ∉ (keysOf s).toFinset := by simpa [← mem_keysOf] using hk
      simp [Finset.erase_eq_self.mpr this]
    · have : k ∈ (keysOf s).toFinset := by simpa [← mem_keysOf] using hk
      simp [Finset.card_erase_of_mem this]
      have : 0 < (keysOf s).toFinset.card := Finset.card_pos.mpr ⟨k, this⟩
      omega

/-- The count of missing names is the size of the set of needed names. -/
private def Counted (needed : NameSet) (missing : Usize) : Prop := missing.val = card needed

private theorem resolve_spec {needed needed' : NameSet} {missing missing' : Usize} {n : U32}
    (hc : Counted needed missing)
    (h : inductive.dependencies.resolve needed missing n = Result.ok (missing', needed')) :
    Counted needed' missing' ∧ (∀ q, setMem needed' q = true ↔ q ≠ n ∧ setMem needed q = true) := by
  unfold inductive.dependencies.resolve at h
  obtain ⟨⟨b, n1⟩, hr, h⟩ := bind_eq_ok h
  obtain ⟨hb, hmem, hcard⟩ := rem_spec hr
  unfold Counted at hc
  cases b with
  | true =>
    simp only [lift, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_, hmem⟩
    simp only [↓reduceIte] at hcard
    have h1 : (1#usize).val ≤ missing.val := by simp; omega
    unfold Counted
    have hw := Leap.Refinement.Models.uscalar_wrapping_sub_val missing 1#usize h1
    erw [hw]
    simp; omega
  | false =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_, hmem⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard
    unfold Counted
    rw [hc, hcard]

/-! ### Resolving the needed names directly -/

private theorem slice_mem {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : x ∈ s.val := by
  obtain ⟨hlt, rfl⟩ := Leap.Refinement.Models.slice_index_val h
  exact List.getElem_mem hlt

/-- Every collected name is still needed or already accounted for by `R`, and `missing` counts the
needed set. -/
private def ResInv (L : List U32) (R : U32 → Prop) (needed : NameSet) (missing : Usize) : Prop :=
  Counted needed missing ∧ ∀ n ∈ L, setMem needed n = true ∨ R n

private theorem ResInv.resolve {L : List U32} {R : U32 → Prop} {needed needed' : NameSet}
    {missing missing' : Usize} {x : U32} (hi : ResInv L R needed missing) (hx : R x)
    (h : inductive.dependencies.resolve needed missing x = Result.ok (missing', needed')) :
    ResInv L R needed' missing' := by
  obtain ⟨hc, hm⟩ := resolve_spec hi.1 h
  refine ⟨hc, fun n hn => ?_⟩
  rcases hi.2 n hn with h1 | h1
  · by_cases hnx : n = x
    · subst hnx; exact .inr hx
    · exact .inl ((hm n).2 ⟨hnx, h1⟩)
  · exact .inr h1

private theorem loop3_spec {L : List U32} {R : U32 → Prop} (recs : Slice env.Decl)
    (hR : ∀ d ∈ recs.val, R d.name) :
    ∀ i needed missing out, inductive.dependencies.check_loop3 recs i needed missing = Result.ok out →
      ResInv L R needed missing → ResInv L R out.1 out.2 := by
  partial_induct inductive.dependencies.check_loop3
  intro loop ih i needed missing out h hinv
  dsimp only at h
  split at h
  · obtain ⟨d, hd, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, n1⟩, hres, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ _ h (hinv.resolve (hR d (slice_mem hd)) hres)
  · cases Result.ok_injective h; exact hinv

private theorem loop4_spec {L : List U32} {R : U32 → Prop} (inds : Slice inductive.Ind)
    (hR : ∀ x ∈ inds.val, R x.d.name) :
    ∀ i needed missing out, inductive.dependencies.check_loop4 inds i needed missing = Result.ok out →
      ResInv L R needed missing → ResInv L R out.1 out.2 := by
  partial_induct inductive.dependencies.check_loop4
  intro loop ih i needed missing out h hinv
  dsimp only at h
  split at h
  · obtain ⟨d, hd, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, n1⟩, hres, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ _ h (hinv.resolve (hR d (slice_mem hd)) hres)
  · cases Result.ok_injective h; exact hinv

private theorem loop5_spec {L : List U32} {R : U32 → Prop} (ctors : Slice inductive.Ctor)
    (hR : ∀ x ∈ ctors.val, R x.d.name) :
    ∀ i needed missing out, inductive.dependencies.check_loop5 ctors i needed missing = Result.ok out →
      ResInv L R needed missing → ResInv L R out.1 out.2 := by
  partial_induct inductive.dependencies.check_loop5
  intro loop ih i needed missing out h hinv
  dsimp only at h
  split at h
  · obtain ⟨d, hd, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, n1⟩, hres, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ _ h (hinv.resolve (hR d (slice_mem hd)) hres)
  · cases Result.ok_injective h; exact hinv

private theorem array_mem {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : x ∈ a.val := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    exact List.mem_of_getElem? hy

private theorem loop2_spec {L : List U32} {R : U32 → Prop} (natives : Array (Option U32) 5#usize)
    (hR : ∀ x, some x ∈ natives.val → R x) :
    ∀ i needed missing out, inductive.dependencies.check_loop2 natives i needed missing = Result.ok out →
      ResInv L R needed missing → ResInv L R out.1 out.2 := by
  partial_induct inductive.dependencies.check_loop2
  intro loop ih i needed missing out h hinv
  obtain ⟨sl, -, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, n1⟩, hres, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    refine ih _ _ _ _ h ?_
    unfold inductive.dependencies.resolve_known_name at hres
    cases o with
    | none => cases Result.ok_injective hres; exact hinv
    | some x => exact hinv.resolve (hR x (array_mem ho)) hres
  · cases Result.ok_injective h; exact hinv

private theorem vec_mem_index {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  obtain ⟨hi, rfl⟩ := Leap.Refinement.Models.vec_index_val h
  exact List.getElem?_eq_getElem hi

/-- Collecting the walk's names into the needed set. -/
private theorem loop1_spec (names : alloc.vec.Vec U32) :
    ∀ i needed missing out, inductive.dependencies.check_loop1 i needed missing names = Result.ok out →
      Counted needed missing → (∀ j x, j < i.val → names.val[j]? = some x → setMem needed x = true) →
      Counted out.1 out.2 ∧ ∀ x ∈ names.val, setMem out.1 x = true := by
  partial_induct inductive.dependencies.check_loop1
  intro loop ih i needed missing out h hc hpre
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, n1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨hb, hmem, hcard⟩ := ins_spec hins
    have hlen : i.val < names.val.length := by
      have := hlt; simp only [alloc.vec.Vec.len, UScalar.lt_equiv] at this ⊢; scalar_tac
    have hi2v : i2.val = i.val + 1 := by
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
        have : names.val.length ≤ Usize.max := names.property
        simp; omega)
    refine ih _ _ _ _ h ?_ ?_
    · unfold Counted at hc ⊢
      have hbound : card n1 ≤ Usize.max := n1.map.sizeBound
      cases b with
      | true =>
        simp only [↓reduceIte] at hm1 hcard
        cases Result.ok_injective hm1
        rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by simp; omega)]
        simp; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hcard
        cases Result.ok_injective hm1
        omega
    · intro j y hj hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hi2v ▸ hj) with hj | rfl
      · exact (hmem y).2 (.inr (hpre j y hj hy))
      · rw [vec_mem_index hx] at hy
        cases hy
        exact (hmem _).2 (.inl rfl)
  · rename_i hge
    cases Result.ok_injective h
    refine ⟨hc, fun x hx => ?_⟩
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    have : ¬ (i.val < names.val.length) := by
      have := hge; simp only [alloc.vec.Vec.len, UScalar.lt_equiv] at this ⊢; scalar_tac
    exact hpre j x (by omega) (by rw [List.getElem?_eq_getElem hj, hjx])

/-! ### The first walk emits every name of the generated syntax -/

private theorem vpush_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- A child of `e` leads below `e` to everything below it. -/
private theorem nodeBelow_cons {nodes : Nat → Option expr_ast.Node} {e c u : U32} {x : expr_ast.Node}
    (hx : nodes e.val = some x) (hc : c ∈ nodeChildren x) (h : NodeBelow nodes c u) : NodeBelow nodes e u := by
  induction h with
  | root => exact .child .root hx hc
  | child _ hy hd ih => exact .child ih hy hd

/-- A mentioned name is a constant or projection owner of a node below. -/
private theorem mentions_below {t : term.Terms} {m n : U32} (h : MentionsName t m n) :
    ∃ u x, NodeBelow (termCell t.scope) m u ∧ termCell t.scope u.val = some x ∧ n ∈ nodeConsts x := by
  induction h with
  | const hx => exact ⟨_, _, .root, hx, by simp [nodeConsts]⟩
  | projOwner hx => exact ⟨_, _, .root, hx, by simp [nodeConsts]⟩
  | appL hx _ ih | appR hx _ ih | lamT hx _ ih | lamB hx _ ih | piT hx _ ih | piB hx _ ih
  | letT hx _ ih | letV hx _ ih | letB hx _ ih | projArg hx _ ih =>
    obtain ⟨u, y, hb, hy, hn⟩ := ih
    exact ⟨u, y, nodeBelow_cons hx (by simp [nodeChildren]) hb, hy, hn⟩

/-- The names the expression walk emits at the node `u`. -/
private def OwnName (t : term.Terms) (SN CN : List (Option U32)) (u n : U32) : Prop :=
  (∃ x, termCell t.scope u.val = some x ∧ n ∈ nodeConsts x) ∨
  (∃ lit, termCell t.scope u.val = some (.Str lit) ∧
    (some n ∈ SN ∨ (some n ∈ CN ∧ ∃ text, scope_backend.Storage.str_literal t.scope u = .ok text ∧
      core.str.Str.is_empty text = .ok false)))

private theorem dependencyTermName_own {t : term.Terms} {known : nbe.Known} {root n : U32}
    (h : DependencyTermName t known root n) :
    ∃ u, NodeBelow (termCell t.scope) root u ∧
      OwnName t (recursorStringDependencies known) (recursorCharacterDependencies known) u n := by
  rcases h with h | ⟨node, lit, hb, hc, hs⟩
  · obtain ⟨u, x, hb, hx, hn⟩ := mentions_below h
    exact ⟨u, hb, .inl ⟨x, hx, hn⟩⟩
  · exact ⟨node, hb, .inr ⟨lit, hc, hs⟩⟩

/-- Every reached node has emitted its names and has its children reached or pending, and every
root is reached or pending. -/
private def ExprInv (t : term.Terms) (SN CN : List (Option U32)) (R : List U32) (seen : NameSet) (todo names : List U32) : Prop :=
  (∀ u, setMem seen u = true → (∀ n, OwnName t SN CN u n → n ∈ names) ∧
    ∀ x c, termCell t.scope u.val = some x → c ∈ nodeChildren x → setMem seen c = true ∨ c ∈ todo) ∧
  ∀ r ∈ R, setMem seen r = true ∨ r ∈ todo

private theorem ExprInv.step {t : term.Terms} {SN CN : List (Option U32)}
    {R : List U32} {seen seen' : NameSet} {todo todo' names names' : List U32} {e : U32} {x : expr_ast.Node}
    (hinv : ExprInv t SN CN R seen (todo ++ [e]) names)
    (hseen : ∀ q, setMem seen' q = true ↔ q = e ∨ setMem seen q = true)
    (hx : termCell t.scope e.val = some x)
    (htodo : ∀ y ∈ todo, y ∈ todo') (hch : ∀ c ∈ nodeChildren x, c ∈ todo')
    (hnames : ∀ y ∈ names, y ∈ names') (hown : ∀ n, OwnName t SN CN e n → n ∈ names') :
    ExprInv t SN CN R seen' todo' names' := by
  have lift_todo : ∀ c, setMem seen c = true ∨ c ∈ todo ++ [e] → setMem seen' c = true ∨ c ∈ todo' := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl ((hseen c).2 (.inr hc))
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr (htodo c hc)
      · simp only [List.mem_singleton] at hc; subst hc; exact .inl ((hseen _).2 (.inl rfl))
  refine ⟨fun u hu => ?_, fun r hr => lift_todo r (hinv.2 r hr)⟩
  rcases (hseen u).1 hu with rfl | hu
  · refine ⟨hown, fun y c hy hc => ?_⟩
    rw [hx] at hy; cases hy
    exact .inr (hch c hc)
  · obtain ⟨h1, h2⟩ := hinv.1 u hu
    exact ⟨fun n hn => hnames n (h1 n hn), fun y c hy hc => lift_todo c (h2 y c hy hc)⟩

private theorem ExprInv.skip {t : term.Terms} {SN CN : List (Option U32)}
    {R : List U32} {seen seen' : NameSet} {todo names : List U32} {e : U32}
    (hinv : ExprInv t SN CN R seen (todo ++ [e]) names) (he : setMem seen e = true)
    (hseen : ∀ q, setMem seen' q = true ↔ q = e ∨ setMem seen q = true) :
    ExprInv t SN CN R seen' todo names := by
  have same : ∀ q, setMem seen' q = true ↔ setMem seen q = true := fun q => by
    rw [hseen q]; constructor
    · rintro (rfl | h); exacts [he, h]
    · exact .inr
  have lift_todo : ∀ c, setMem seen c = true ∨ c ∈ todo ++ [e] → setMem seen' c = true ∨ c ∈ todo := by
    intro c hc
    rcases hc with hc | hc
    · exact .inl ((same c).2 hc)
    · rcases List.mem_append.mp hc with hc | hc
      · exact .inr hc
      · simp only [List.mem_singleton] at hc; subst hc; exact .inl ((same _).2 he)
  refine ⟨fun u hu => ?_, fun r hr => lift_todo r (hinv.2 r hr)⟩
  obtain ⟨h1, h2⟩ := hinv.1 u ((same u).1 hu)
  exact ⟨h1, fun y c hy hc => lift_todo c (h2 y c hy hc)⟩

private theorem append_known_names_spec {slots : Slice (Option U32)} :
    ∀ names i out, inductive.dependencies.append_known_names_loop slots names i = Result.ok out →
      (∀ y ∈ names.val, y ∈ out.val) ∧ ∀ j n, i.val ≤ j → slots.val[j]? = some (some n) → n ∈ out.val := by
  partial_induct inductive.dependencies.append_known_names_loop
  intro loop ih names i out h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2v : i2.val = i.val + 1 := by
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
        have : slots.val.length ≤ Usize.max := slots.property
        have := hlt; simp only [Slice.len, UScalar.lt_equiv] at this; simp; scalar_tac)
    obtain ⟨hl, hr⟩ := ih _ _ _ h
    obtain ⟨hlt', rfl⟩ := Leap.Refinement.Models.slice_index_val ho
    have keep : ∀ y ∈ names.val, y ∈ n1.val := by
      unfold inductive.dependencies.append_known_name at hn1
      split at hn1
      · cases Result.ok_injective hn1; exact fun y hy => hy
      · rw [vpush_val hn1]; exact fun y hy => List.mem_append_left _ hy
    refine ⟨fun y hy => hl y (keep y hy), fun j n hj hs => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact hr j n (by omega) hs
    · rw [List.getElem?_eq_getElem hlt'] at hs
      cases hs' : slots.val[i.val] with
      | none => rw [hs'] at hs; cases hs
      | some m =>
        rw [hs'] at hs; cases hs
        unfold inductive.dependencies.append_known_name at hn1
        rw [hs'] at hn1
        exact hl _ (by rw [vpush_val hn1]; simp)
  · rename_i hge
    cases Result.ok_injective h
    refine ⟨fun y hy => hy, fun j n hj hs => ?_⟩
    have : slots.val.length ≤ i.val := by
      have := hge; simp only [Slice.len, UScalar.lt_equiv] at this; scalar_tac
    have := (List.getElem?_eq_none_iff.mpr (by omega : slots.val.length ≤ j))
    rw [this] at hs; cases hs

private theorem ownName_cell {t : term.Terms} {SN CN : List (Option U32)} {e n : U32} {x : expr_ast.Node}
    (hx : termCell t.scope e.val = some x) (h : OwnName t SN CN e n) :
    n ∈ nodeConsts x ∨ ∃ lit, x = .Str lit ∧ (some n ∈ SN ∨ (some n ∈ CN ∧ ∃ text,
      scope_backend.Storage.str_literal t.scope e = .ok text ∧ core.str.Str.is_empty text = .ok false)) := by
  rcases h with ⟨y, hy, hn⟩ | ⟨lit, hy, hs⟩
  · rw [hx] at hy; cases hy; exact .inl hn
  · rw [hx] at hy; cases hy; exact .inr ⟨lit, rfl, hs⟩

/-- The first walk (`dependencies.rs:82-112`) keeps `ExprInv` and ends with nothing pending. -/
private theorem expressions_spec (t : term.Terms) (SN : Array (Option U32) 3#usize)
    (CN : Array (Option U32) 2#usize) (R : List U32) (wf : TermStoreWF t.scope)
    (cells : TermCellsDecode t.scope) :
    ∀ dw out, inductive.dependencies.DependencyWalk.expressions_loop dw = Result.ok out →
      dw.terms = t → dw.string_names = SN → dw.character_names = CN →
      ExprInv t SN.val CN.val R dw.seen dw.terms_todo.val dw.names.val →
      out.terms = t ∧ ExprInv t SN.val CN.val R out.seen ([] : List U32) out.names.val := by
  partial_induct inductive.dependencies.DependencyWalk.expressions_loop
  intro loop ih dw out h hterms hSN hCN hinv
  obtain ⟨⟨o, v⟩, hpop, h⟩ := bind_eq_ok h
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, htodo⟩
  · cases Result.ok_injective h
    rw [hnil] at hinv
    exact ⟨hterms, hinv⟩
  rw [htodo] at hinv
  obtain ⟨⟨b, hs⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨hb, hmem, -⟩ := ins_spec hins
  cases b with
  | false =>
    have he : setMem dw.seen e = true := by
      cases hse : setMem dw.seen e
      · rw [hse] at hb; cases hb
      · rfl
    exact ih _ _ h hterms hSN hCN (ExprInv.skip hinv he hmem)
  | true =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    have hlt : e.val < termLen dw.terms.scope := by
      have hnv' := hnv
      unfold scope_backend.Storage.view_node at hnv'
      simp only [lift, bind_ok] at hnv'
      obtain ⟨p, hp, -⟩ := bind_eq_ok hnv'
      rw [hterms] at hp ⊢
      have hc' := wf.packed.arenaCell_of_packed_uncached hp
      rw [cast_usize_val] at hc'
      exact wf.packed.some_lt hc'
    rw [hterms] at hlt hnv
    obtain ⟨x, hx⟩ := cells e.val hlt
    have hv := view_node_cell wf.packed wf.extra hnv hx
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨hsA, vA, nA⟩, hs2, h⟩ := bind_eq_ok h
    have hrec := ih _ _ h hterms hSN hCN
    cases nv with
    | Const n emp =>
      obtain ⟨_, _, us, -, -, -, rfl, -⟩ := hv
      obtain ⟨v1, hv1, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs2
      refine hrec (ExprInv.step hinv hmem hx (fun y hy => hy) (by simp [nodeChildren])
        (fun y hy => by rw [vpush_val hv1]; exact List.mem_append_left _ hy) (fun m hm => ?_))
      rcases ownName_cell hx hm with hm | ⟨lit, hl, -⟩
      · simp only [nodeConsts, List.mem_singleton] at hm; subst hm; rw [vpush_val hv1]; simp
      · cases hl
    | App a c | Lam a c | Pi a c =>
      subst hv
      cases Result.ok_injective hs1
      obtain ⟨v4, hv4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨v5, hv5, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      refine hrec (ExprInv.step hinv hmem hx
        (fun y hy => by rw [vpush_val hv5, vpush_val hv4]; simp [hy])
        (fun y hy => by
          simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hy
          rw [vpush_val hv5, vpush_val hv4]; rcases hy with rfl | rfl <;> simp)
        (fun y hy => hy) (fun m hm => ?_))
      rcases ownName_cell hx hm with hm | ⟨lit, hl, -⟩
      · simp [nodeConsts] at hm
      · cases hl
    | Let a c d =>
      subst hv
      obtain ⟨v1, hv1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨v2, hv2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨v3, hv3, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs2
      refine hrec (ExprInv.step hinv hmem hx
        (fun y hy => by rw [vpush_val hv3, vpush_val hv2, vpush_val hv1]; simp [hy])
        (fun y hy => by
          simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hy
          rw [vpush_val hv3, vpush_val hv2, vpush_val hv1]; rcases hy with rfl | rfl | rfl <;> simp)
        (fun y hy => hy) (fun m hm => ?_))
      rcases ownName_cell hx hm with hm | ⟨lit, hl, -⟩
      · simp [nodeConsts] at hm
      · cases hl
    | Proj n k a =>
      subst hv
      obtain ⟨v1, hv1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨v2, hv2, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs2
      refine hrec (ExprInv.step hinv hmem hx
        (fun y hy => by rw [vpush_val hv2]; exact List.mem_append_left _ hy)
        (fun y hy => by
          simp only [nodeChildren, List.mem_singleton] at hy
          subst hy; rw [vpush_val hv2]; simp)
        (fun y hy => by rw [vpush_val hv1]; exact List.mem_append_left _ hy) (fun m hm => ?_))
      rcases ownName_cell hx hm with hm | ⟨lit, hl, -⟩
      · simp only [nodeConsts, List.mem_singleton] at hm; subst hm; rw [vpush_val hv1]; simp
      · cases hl
    | Str =>
      obtain ⟨lit, rfl⟩ := hv
      obtain ⟨sl, hsl, hs1⟩ := bind_eq_ok hs1
      simp only [lift] at hsl
      cases Result.ok_injective hsl
      obtain ⟨v1, hv1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
      obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨keep1, slots1⟩ := append_known_names_spec _ _ _ hv1
      have inSN : ∀ m, some m ∈ SN.val → m ∈ v1.val := by
        intro m hm
        obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
        refine slots1 j m (Nat.zero_le _) ?_
        rw [hSN]
        simp only [Array.to_slice, Slice.from_val]
        rw [List.getElem?_eq_getElem hj, hjm]
      rw [hterms] at hs4
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs2
        refine hrec (ExprInv.step hinv hmem hx (fun y hy => hy) (by simp [nodeChildren]) keep1 (fun m hm => ?_))
        rcases ownName_cell hx hm with hm | ⟨lit', hl, hs⟩
        · simp [nodeConsts] at hm
        · rcases hs with hs | ⟨-, text, ht, he⟩
          · exact inSN m hs
          · rw [hs4] at ht; cases Result.ok_injective ht; rw [hb1] at he; cases Result.ok_injective he
      | false =>
        obtain ⟨sl2, hsl2, hs1⟩ := bind_eq_ok hs1
        simp only [lift] at hsl2
        cases Result.ok_injective hsl2
        obtain ⟨v2, hv2, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs2
        obtain ⟨keep2, slots2⟩ := append_known_names_spec _ _ _ hv2
        refine hrec (ExprInv.step hinv hmem hx (fun y hy => hy) (by simp [nodeChildren])
          (fun y hy => keep2 y (keep1 y hy)) (fun m hm => ?_))
        rcases ownName_cell hx hm with hm | ⟨lit', hl, hs⟩
        · simp [nodeConsts] at hm
        · rcases hs with hs | ⟨hs, -⟩
          · exact keep2 m (inSN m hs)
          · obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hs
            refine slots2 j m (Nat.zero_le _) ?_
            rw [hCN]
            simp only [Array.to_slice, Slice.from_val]
            rw [List.getElem?_eq_getElem hj, hjm]
    | Nat | Bound j | Free j | «Sort» j =>
      obtain ⟨kk, rfl⟩ := hv
      cases Result.ok_injective hs1
      cases Result.ok_injective hs2
      refine hrec (ExprInv.step hinv hmem hx (fun y hy => hy) (by simp [nodeChildren]) (fun y hy => hy)
        (fun m hm => ?_))
      rcases ownName_cell hx hm with hm | ⟨lit, hl, -⟩
      · simp [nodeConsts] at hm
      · cases hl

/-! ### The second walk records only names reachable from the formers and constructors -/

/-- A name mentioned at a node below `root` is mentioned at `root`. -/
private theorem mentions_of_below {t : term.Terms} {root e : U32} (hb : NodeBelow (termCell t.scope) root e) :
    ∀ {m}, MentionsName t e m → MentionsName t root m := by
  induction hb with
  | root => exact fun h => h
  | @child u x c _ hx hc ih =>
    intro m h
    apply ih
    cases x with
    | App f a =>
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .appL hx h
      · exact .appR hx h
    | Lam a b =>
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .lamT hx h
      · exact .lamB hx h
    | Pi a b =>
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .piT hx h
      · exact .piB hx h
    | Let a b d =>
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact .letT hx h
      · exact .letV hx h
      · exact .letB hx h
    | Proj n i a =>
      simp only [nodeChildren, List.mem_singleton] at hc
      subst hc
      exact .projArg hx h
    | _ => simp [nodeChildren] at hc

private theorem record_name_spec {L : List U32} {R : U32 → Prop} {names : alloc.vec.Vec U32}
    {seen needed : NameSet} {missing : Usize} {n : U32} {out : alloc.vec.Vec U32 × NameSet × NameSet × Usize}
    (h : inductive.dependencies.record_name names seen needed missing n = Result.ok out)
    (hinv : ResInv L R needed missing) (hn : R n) :
    ResInv L R out.2.2.1 out.2.2.2 ∧ ∀ y ∈ out.1.val, y ∈ names.val ∨ y = n := by
  unfold inductive.dependencies.record_name at h
  obtain ⟨⟨b, s1⟩, -, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    obtain ⟨⟨m1, n1⟩, hres, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨hinv.resolve hn hres, fun y hy => ?_⟩
    rw [vpush_val hv] at hy
    simpa using hy
  | false =>
    cases Result.ok_injective h
    exact ⟨hinv, fun y hy => .inl hy⟩

private theorem record_known_names_spec {L : List U32} {R : U32 → Prop} {slots : Slice (Option U32)}
    (hR : ∀ n, some n ∈ slots.val → R n) :
    ∀ names seen needed missing i out,
      inductive.dependencies.record_known_names_loop slots names seen needed missing i = Result.ok out →
      ResInv L R needed missing →
      ResInv L R out.2.2.1 out.2.2.2 ∧ ∀ y ∈ out.1.val, y ∈ names.val ∨ some y ∈ slots.val := by
  partial_induct inductive.dependencies.record_known_names_loop
  intro loop ih names seen needed missing i out h hinv
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · split at hs
    · obtain ⟨o, ho, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨v1, s1, n1, m1⟩, hrec, hs⟩ := bind_eq_ok hs
      obtain ⟨i2, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hmem := slice_mem ho
      unfold inductive.dependencies.record_known_name at hrec
      cases o with
      | none =>
        cases Result.ok_injective hrec
        exact ih _ _ _ _ _ _ h hinv
      | some x =>
        obtain ⟨hinv', hnames⟩ := record_name_spec hrec hinv (hR x hmem)
        obtain ⟨hfin, hout⟩ := ih _ _ _ _ _ _ h hinv'
        refine ⟨hfin, fun y hy => ?_⟩
        rcases hout y hy with hy | hy
        · rcases hnames y hy with hy | rfl
          · exact .inl hy
          · exact .inr hmem
        · exact .inr hy
    · cases Result.ok_injective hs
      cases Result.ok_injective h
      exact ⟨hinv, fun y hy => .inl hy⟩
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    exact ⟨hinv, fun y hy => .inl hy⟩

/-- In the second walk every queued node lies below a root of a row whose name satisfies `P`, every
walked name satisfies `P`, and `missing` counts the collected names still needed. -/
private def SlowInv (t : term.Terms) (rows : U32 → Option env.Decl) (P : U32 → Prop) (L : List U32)
    (R : U32 → Prop) (todo names : List U32) (needed : NameSet) (missing : Usize) : Prop :=
  ResInv L R needed missing ∧ (∀ x ∈ names, P x) ∧
  ∀ e ∈ todo, ∃ n raw r, P n ∧ rows n = some raw ∧ r ∈ declRoots raw ∧ NodeBelow (termCell t.scope) r e

private theorem vpop_spec {v v' : alloc.vec.Vec U32} {o : Option U32}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v')) :
    (o = none ∧ v'.val = []) ∨ ∃ e, o = some e ∧ v.val = v'.val ++ [e] := by
  rcases vec_pop_spec h with ⟨h1, h2⟩ | h3
  · refine .inl ⟨h1, ?_⟩
    unfold alloc.vec.Vec.pop at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp [h2]
  · exact .inr h3

private theorem SlowInv.step {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop} {L : List U32}
    {R : U32 → Prop} {v todo' names names' : List U32} {needed needed' : NameSet} {missing missing' : Usize}
    {e : U32} {x : expr_ast.Node}
    (hinv : SlowInv t rows P L R (v ++ [e]) names needed missing)
    (hx : termCell t.scope e.val = some x)
    (htodo : ∀ y ∈ todo', y ∈ v ∨ y ∈ nodeChildren x) (hnames : ∀ y ∈ names', y ∈ names ∨ P y)
    (hres : ResInv L R needed' missing') :
    SlowInv t rows P L R todo' names' needed' missing' := by
  obtain ⟨-, hP, hprov⟩ := hinv
  obtain ⟨n0, raw, r, hP0, hrow, hr, hb⟩ := hprov e (by simp)
  refine ⟨hres, fun y hy => (hnames y hy).elim (hP y) id, fun y hy => ?_⟩
  rcases htodo y hy with hy | hy
  · exact hprov y (List.mem_append_left _ hy)
  · exact ⟨n0, raw, r, hP0, hrow, hr, .child hb hx hy⟩

/-- The provenance of the node popped by the second walk. -/
private theorem SlowInv.top {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop} {L : List U32}
    {R : U32 → Prop} {v names : List U32} {needed : NameSet} {missing : Usize} {e : U32}
    (hinv : SlowInv t rows P L R (v ++ [e]) names needed missing) :
    ∃ n raw r, P n ∧ rows n = some raw ∧ r ∈ declRoots raw ∧ NodeBelow (termCell t.scope) r e :=
  hinv.2.2 e (by simp)

private theorem SlowInv.skip {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop} {L : List U32}
    {R : U32 → Prop} {v names : List U32} {needed : NameSet} {missing : Usize} {e : U32}
    (hinv : SlowInv t rows P L R (v ++ [e]) names needed missing) :
    SlowInv t rows P L R v names needed missing :=
  ⟨hinv.1, hinv.2.1, fun y hy => hinv.2.2 y (List.mem_append_left _ hy)⟩

/-- The second expression walk (`dependencies.rs:116-153`) keeps `SlowInv`. -/
private theorem expressions_resolving_spec {s : parse.Input} {rows : U32 → Option env.Decl} {known : nbe.Known}
    {P : U32 → Prop} {L : List U32} {R : U32 → Prop}
    (hstep : ∀ n raw m, P n → rows n = some raw → DependencyRowName s known raw m → P m)
    (hPR : ∀ n, P n → R n)
    (SN : Array (Option U32) 3#usize) (CN : Array (Option U32) 2#usize)
    (hSNv : SN.val = recursorStringDependencies known) (hCNv : CN.val = recursorCharacterDependencies known)
    (wf : TermStoreWF s.t.scope) (cells : TermCellsDecode s.t.scope) :
    ∀ dw seen needed missing out,
      inductive.dependencies.DependencyWalk.expressions_resolving_loop dw seen needed missing = Result.ok out →
      dw.terms = s.t → dw.string_names = SN → dw.character_names = CN →
      SlowInv s.t rows P L R dw.terms_todo.val dw.names.val needed missing →
      out.1.terms = s.t ∧ out.1.string_names = SN ∧ out.1.character_names = CN ∧
        SlowInv s.t rows P L R out.1.terms_todo.val out.1.names.val out.2.2.1 out.2.2.2 := by
  partial_induct inductive.dependencies.DependencyWalk.expressions_resolving_loop
  intro loop ih dw seen needed missing out h hterms hSN hCN hinv
  -- a name met at a node below a root of a `P` row satisfies `P`
  have reach : ∀ {e m}, (∃ n raw r, P n ∧ rows n = some raw ∧ r ∈ declRoots raw ∧
      NodeBelow (termCell s.t.scope) r e) →
      (∀ r, NodeBelow (termCell s.t.scope) r e → DependencyTermName s.t known r m) → P m := by
    intro e m ⟨n, raw, r, hn, hrow, hr, hb⟩ hm
    exact hstep n raw m hn hrow (.inl ⟨r, hr, hm r hb⟩)
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  split at hst
  · obtain ⟨⟨o, v⟩, hpop, hst⟩ := bind_eq_ok hst
    rcases vpop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, htodo⟩
    · cases Result.ok_injective hst
      cases Result.ok_injective h
      exact ⟨hterms, hSN, hCN, hinv.1, hinv.2.1, by simp [hnil]⟩
    rw [htodo] at hinv
    obtain ⟨⟨b, hs⟩, hins, hst⟩ := bind_eq_ok hst
    cases b with
    | false =>
      cases Result.ok_injective hst
      exact ih _ _ _ _ _ h hterms hSN hCN hinv.skip
    | true =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hst
      obtain ⟨nv, hnv, hst⟩ := bind_eq_ok hst
      have hlt : e.val < termLen dw.terms.scope := by
        have hnv' := hnv
        unfold scope_backend.Storage.view_node at hnv'
        simp only [lift, bind_ok] at hnv'
        obtain ⟨p, hp, -⟩ := bind_eq_ok hnv'
        rw [hterms] at hp ⊢
        have hc' := wf.packed.arenaCell_of_packed_uncached hp
        rw [cast_usize_val] at hc'
        exact wf.packed.some_lt hc'
      rw [hterms] at hlt hnv
      obtain ⟨x, hx⟩ := cells e.val hlt
      have hv := view_node_cell wf.packed wf.extra hnv hx
      have hprov := hinv.top
      obtain ⟨s2, hs2, hst⟩ := bind_eq_ok hst
      obtain ⟨⟨hsA, vA, nA, seenA, neededA, missingA⟩, hs3, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      have hrec := ih _ _ _ _ _ h hterms hSN hCN
      cases nv with
      | Const n emp =>
        obtain ⟨_, _, us, -, -, -, rfl, -⟩ := hv
        obtain ⟨⟨v1, s1, n1, m1⟩, hr1, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        have hPn : P n := reach hprov fun r hb => .inl (mentions_of_below hb (.const hx))
        obtain ⟨hres, hnm⟩ := record_name_spec hr1 hinv.1 (hPR n hPn)
        exact hrec (hinv.step hx (fun y hy => .inl hy)
          (fun y hy => (hnm y hy).imp id (fun h => by subst h; exact hPn)) hres)
      | App a c | Lam a c | Pi a c =>
        subst hv
        cases Result.ok_injective hs2
        obtain ⟨v4, hv4, hs3⟩ := bind_eq_ok hs3
        obtain ⟨v5, hv5, hs3⟩ := bind_eq_ok hs3
        cases Result.ok_injective hs3
        exact hrec (hinv.step hx
          (fun y hy => by
            rw [vpush_val hv5, vpush_val hv4] at hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with (hy | rfl) | rfl
            · exact .inl hy
            all_goals exact .inr (by simp [nodeChildren]))
          (fun y hy => .inl hy) hinv.1)
      | Let a c d =>
        subst hv
        obtain ⟨v1, hv1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v3, hv3, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        exact hrec (hinv.step hx
          (fun y hy => by
            rw [vpush_val hv3, vpush_val hv2, vpush_val hv1] at hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with ((hy | rfl) | rfl) | rfl
            · exact .inl hy
            all_goals exact .inr (by simp [nodeChildren]))
          (fun y hy => .inl hy) hinv.1)
      | Proj n k a =>
        subst hv
        obtain ⟨⟨v1, s1, n1, m1⟩, hr1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨v2, hv2, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        have hPn : P n := reach hprov fun r hb => .inl (mentions_of_below hb (.projOwner hx))
        obtain ⟨hres, hnm⟩ := record_name_spec hr1 hinv.1 (hPR n hPn)
        exact hrec (hinv.step hx
          (fun y hy => by
            rw [vpush_val hv2] at hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact .inl hy
            · exact .inr (by simp [nodeChildren]))
          (fun y hy => (hnm y hy).imp id (fun h => by subst h; exact hPn)) hres)
      | Str =>
        obtain ⟨lit, rfl⟩ := hv
        obtain ⟨sl, hsl, hs2⟩ := bind_eq_ok hs2
        simp only [lift] at hsl
        cases Result.ok_injective hsl
        obtain ⟨⟨v1, s1, n1, m1⟩, hr1, hs2⟩ := bind_eq_ok hs2
        have hSl : ∀ m, some m ∈ (Array.to_slice dw.string_names).val → R m := by
          intro m hm
          rw [hSN] at hm
          simp only [Array.to_slice, Slice.from_val] at hm
          rw [hSNv] at hm
          exact hPR m (reach hprov fun r hb => .inr ⟨e, lit, hb, hx, .inl hm⟩)
        obtain ⟨hres1, hnm1⟩ := record_known_names_spec hSl _ _ _ _ _ _ hr1 hinv.1
        have hnames1 : ∀ y ∈ v1.val, y ∈ dw.names.val ∨ P y := by
          intro y hy
          rcases hnm1 y hy with hy | hy
          · exact .inl hy
          · right
            rw [hSN] at hy
            simp only [Array.to_slice, Slice.from_val] at hy
            rw [hSNv] at hy
            exact reach hprov fun r hb => .inr ⟨e, lit, hb, hx, .inl hy⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at hs2
        split at hs2
        · obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
          obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
          rw [hterms] at hs5
          cases b1 with
          | true =>
            cases Result.ok_injective hs2
            cases Result.ok_injective hs3
            exact hrec (hinv.step hx (fun y hy => .inl hy) hnames1 hres1)
          | false =>
            obtain ⟨sl2, hsl2, hs2⟩ := bind_eq_ok hs2
            simp only [lift] at hsl2
            cases Result.ok_injective hsl2
            obtain ⟨⟨v2, s2', n2, m2⟩, hr2, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            cases Result.ok_injective hs3
            have hCh : ∀ m, some m ∈ CN.val → P m := by
              intro m hm
              rw [hCNv] at hm
              exact reach hprov fun r hb => .inr ⟨e, lit, hb, hx, .inr ⟨hm, s5, hs5, hb1⟩⟩
            have hCl : ∀ m, some m ∈ (Array.to_slice dw.character_names).val → R m := by
              intro m hm
              rw [hCN] at hm
              simp only [Array.to_slice, Slice.from_val] at hm
              exact hPR m (hCh m hm)
            obtain ⟨hres2, hnm2⟩ := record_known_names_spec hCl _ _ _ _ _ _ hr2 hres1
            exact hrec (hinv.step hx (fun y hy => .inl hy)
              (fun y hy => by
                rcases hnm2 y hy with hy | hy
                · exact hnames1 y hy
                · right
                  rw [hCN] at hy
                  simp only [Array.to_slice, Slice.from_val] at hy
                  exact hCh y hy) hres2)
        · cases Result.ok_injective hs2
          cases Result.ok_injective hs3
          exact hrec (hinv.step hx (fun y hy => .inl hy) hnames1 hres1)
      | Nat | Bound j | Free j | «Sort» j =>
        cases Result.ok_injective hs2
        cases Result.ok_injective hs3
        exact hrec (hinv.step hx (fun y hy => .inl hy) (fun y hy => .inl hy) hinv.1)
  · cases Result.ok_injective hst
    cases Result.ok_injective h
    exact ⟨hterms, hSN, hCN, hinv⟩

private theorem vec_mem {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) : x ∈ v.val := by
  rw [alloc.vec.Vec.index_slice_index] at h
  obtain ⟨hi, rfl⟩ := Leap.Refinement.Models.vec_index_val h
  exact List.getElem_mem hi

/-- The walk's fixed fields: terms and the string and character name slots. -/
private def SameWalk (a b : inductive.dependencies.DependencyWalk) : Prop :=
  b.terms = a.terms ∧ b.string_names = a.string_names ∧ b.character_names = a.character_names

private theorem SameWalk.refl (a : inductive.dependencies.DependencyWalk) : SameWalk a a := ⟨rfl, rfl, rfl⟩

private theorem SameWalk.trans {a b c : inductive.dependencies.DependencyWalk} (h1 : SameWalk a b)
    (h2 : SameWalk b c) : SameWalk a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Recording names of the vector `xs` (a former's constructors or its block) while some are missing. -/
private theorem decl_loop0_spec {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {L : List U32} {R : U32 → Prop} (hPR : ∀ n, P n → R n) :
    ∀ dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out,
      inductive.dependencies.DependencyWalk.declaration_resolving_loop0 dw input d seen needed missing i i1
        ctors b b1 i2 all i3 i4 i5 = Result.ok out →
      (∀ x ∈ ctors.val, P x) →
      SlowInv t rows P L R dw.terms_todo.val dw.names.val needed missing →
      out.2.1 = d ∧ out.1.terms_todo = dw.terms_todo ∧ SameWalk dw out.1 ∧
        SlowInv t rows P L R out.1.terms_todo.val out.1.names.val out.2.2.2.1 out.2.2.2.2 := by
  partial_induct inductive.dependencies.DependencyWalk.declaration_resolving_loop0
  intro loop ih dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out h hP hinv
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  split at hst
  · split at hst
    · obtain ⟨x, hx, hst⟩ := bind_eq_ok hst
      obtain ⟨⟨v, s1, n1, m1⟩, hr, hst⟩ := bind_eq_ok hst
      obtain ⟨i8, -, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      have hPx : P x := hP x (vec_mem hx)
      obtain ⟨hres, hnm⟩ := record_name_spec hr hinv.1 (hPR x hPx)
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      exact ih { dw with names := v } input d s1 n1 m1 i i1 ctors b b1 i2 all i3 i4 i8 out h hP
        ⟨hres, fun y hy => (hnm y hy).elim (hinv.2.1 y) (fun h => by subst h; exact hPx), hinv.2.2⟩
    · cases Result.ok_injective hst
      cases Result.ok_injective h
      exact ⟨rfl, rfl, SameWalk.refl _, hinv⟩
  · cases Result.ok_injective hst
    cases Result.ok_injective h
    exact ⟨rfl, rfl, SameWalk.refl _, hinv⟩

private theorem decl_loop1_spec {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {L : List U32} {R : U32 → Prop} (hPR : ∀ n, P n → R n) :
    ∀ dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out,
      inductive.dependencies.DependencyWalk.declaration_resolving_loop1 dw input d seen needed missing i i1
        ctors b b1 i2 all i3 i4 i5 = Result.ok out →
      (∀ x ∈ all.val, P x) →
      SlowInv t rows P L R dw.terms_todo.val dw.names.val needed missing →
      out.1.terms_todo = dw.terms_todo ∧ SameWalk dw out.1 ∧
        SlowInv t rows P L R out.1.terms_todo.val out.1.names.val out.2.2.1 out.2.2.2 := by
  partial_induct inductive.dependencies.DependencyWalk.declaration_resolving_loop1
  intro loop ih dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out h hP hinv
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  split at hst
  · split at hst
    · obtain ⟨x, hx, hst⟩ := bind_eq_ok hst
      obtain ⟨⟨v, s1, n1, m1⟩, hr, hst⟩ := bind_eq_ok hst
      obtain ⟨i8, -, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      have hPx : P x := hP x (vec_mem hx)
      obtain ⟨hres, hnm⟩ := record_name_spec hr hinv.1 (hPR x hPx)
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      exact ih { dw with names := v } input d s1 n1 m1 i i1 ctors b b1 i2 all i3 i4 i8 out h hP
        ⟨hres, fun y hy => (hnm y hy).elim (hinv.2.1 y) (fun h => by subst h; exact hPx), hinv.2.2⟩
    · cases Result.ok_injective hst
      cases Result.ok_injective h
      exact ⟨rfl, SameWalk.refl _, hinv⟩
  · cases Result.ok_injective hst
    cases Result.ok_injective h
    exact ⟨rfl, SameWalk.refl _, hinv⟩

/-- Recording a recursor's rule constructors and queueing its rule right-hand sides. -/
private theorem decl_loop2_spec {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {L : List U32} {R : U32 → Prop} (hPR : ∀ n, P n → R n) {n0 : U32} {d0 : env.Decl}
    (hn0 : P n0) (hrow : rows n0 = some d0) :
    ∀ dw input d seen needed missing i i1 i2 i3 rules b induct i4 out,
      inductive.dependencies.DependencyWalk.declaration_resolving_loop2 dw input d seen needed missing i i1
        i2 i3 rules b induct i4 = Result.ok out →
      (∀ r ∈ rules.val, P r.ctor ∧ r.rhs ∈ declRoots d0) →
      SlowInv t rows P L R dw.terms_todo.val dw.names.val needed missing →
      SameWalk dw out.1 ∧ SlowInv t rows P L R out.1.terms_todo.val out.1.names.val out.2.2.1 out.2.2.2 := by
  partial_induct inductive.dependencies.DependencyWalk.declaration_resolving_loop2
  intro loop ih dw input d seen needed missing i i1 i2 i3 rules b induct i4 out h hP hinv
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  split at hst
  · split at hst
    · obtain ⟨r, hr0, hst⟩ := bind_eq_ok hst
      obtain ⟨⟨v, s1, n1, m1⟩, hrec, hst⟩ := bind_eq_ok hst
      obtain ⟨r1, hr1, hst⟩ := bind_eq_ok hst
      obtain ⟨v1, hv1, hst⟩ := bind_eq_ok hst
      obtain ⟨i6, -, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      obtain ⟨hPc, -⟩ := hP r (vec_mem hr0)
      obtain ⟨-, hroot⟩ := hP r1 (vec_mem hr1)
      obtain ⟨hres, hnm⟩ := record_name_spec hrec hinv.1 (hPR _ hPc)
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      exact ih { dw with terms_todo := v1, names := v } input d s1 n1 m1 i i1 i2 i3 rules b induct i6 out h hP
        ⟨hres, fun y hy => (hnm y hy).elim (hinv.2.1 y) (fun h => by subst h; exact hPc), fun y hy => by
          rw [vpush_val hv1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hinv.2.2 y hy
          · simp only [List.mem_singleton] at hy; subst hy
            exact ⟨n0, d0, _, hn0, hrow, hroot, .root⟩⟩
    · cases Result.ok_injective hst
      cases Result.ok_injective h
      exact ⟨SameWalk.refl _, hinv⟩
  · cases Result.ok_injective hst
    cases Result.ok_injective h
    exact ⟨SameWalk.refl _, hinv⟩

private theorem SlowInv.push_root {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {L : List U32} {R : U32 → Prop} {todo names : List U32} {needed : NameSet} {missing : Usize}
    {n0 : U32} {d : env.Decl} {r : U32} (hn0 : P n0) (hrow : rows n0 = some d) (hr : r ∈ declRoots d)
    (hinv : SlowInv t rows P L R todo names needed missing) :
    SlowInv t rows P L R (todo ++ [r]) names needed missing := by
  refine ⟨hinv.1, hinv.2.1, fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact hinv.2.2 y hy
  · simp only [List.mem_singleton] at hy; subst hy
    exact ⟨n0, d, _, hn0, hrow, hr, .root⟩

private theorem SlowInv.record {t : term.Terms} {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {L : List U32} {R : U32 → Prop} (hPR : ∀ n, P n → R n) {todo : List U32} {names : alloc.vec.Vec U32}
    {seen needed : NameSet} {missing : Usize} {x : U32} {out : alloc.vec.Vec U32 × NameSet × NameSet × Usize}
    (h : inductive.dependencies.record_name names seen needed missing x = Result.ok out) (hx : P x)
    (hinv : SlowInv t rows P L R todo names.val needed missing) :
    SlowInv t rows P L R todo out.1.val out.2.2.1 out.2.2.2 := by
  obtain ⟨hres, hnm⟩ := record_name_spec h hinv.1 (hPR x hx)
  exact ⟨hres, fun y hy => (hnm y hy).elim (hinv.2.1 y) (fun h => by subst h; exact hx), hinv.2.2⟩

private theorem quot_kind_lift_or_ind {kind : String} {sk : Str} {b b1 : Bool}
    (hs : alloc.string.String.as_str kind = Result.ok sk)
    (hb : Str.Insts.CoreCmpPartialEqStr.eq sk (toStr "lift") = Result.ok b)
    (hb1 : (if b then Result.ok true else do
        let b2 ← Str.Insts.CoreCmpPartialEqStr.eq sk (toStr "ind")
        if b2 then Result.ok true else Result.ok false) = Result.ok b1)
    (htrue : b1 = true) : kind = "lift" ∨ kind = "ind" := by
  subst htrue
  unfold alloc.string.String.as_str at hs
  unfold Str.Insts.CoreCmpPartialEqStr.eq at hb
  cases b with
  | true =>
    have heq : sk = toStr "lift" := by simpa using (Result.ok_injective hb).symm
    subst heq
    exact .inl (Layered.Check.strOfString_inj (Layered.Check.lit_fits _ (by decide)) hs
      (Layered.Check.strOfString_toStr (Layered.Check.lit_fits _ (by decide))))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb1
    obtain ⟨b2, hb2, hb1⟩ := bind_eq_ok hb1
    unfold Str.Insts.CoreCmpPartialEqStr.eq at hb2
    cases b2 with
    | true =>
      have heq : sk = toStr "ind" := by simpa using (Result.ok_injective hb2).symm
      subst heq
      exact .inr (Layered.Check.strOfString_inj (Layered.Check.lit_fits _ (by decide)) hs
        (Layered.Check.strOfString_toStr (Layered.Check.lit_fits _ (by decide))))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      cases Result.ok_injective hb1

/-- Expanding a dequeued row (`dependencies.rs:166-216`) keeps `SlowInv`: it queues the row's roots and
records the names of its metadata and quotient prerequisites. -/
private theorem declaration_resolving_spec {s : parse.Input} {rows : U32 → Option env.Decl}
    {known : nbe.Known} {P : U32 → Prop} {L : List U32} {R : U32 → Prop}
    (hstep : ∀ n raw m, P n → rows n = some raw → DependencyRowName s known raw m → P m)
    (hPR : ∀ n, P n → R n) {n0 : U32} {d : env.Decl} (hn0 : P n0) (hrow : rows n0 = some d)
    {dw : inductive.dependencies.DependencyWalk} {seen needed : NameSet} {missing : Usize}
    {out : inductive.dependencies.DependencyWalk × NameSet × NameSet × Usize}
    (h : inductive.dependencies.DependencyWalk.declaration_resolving dw s d seen needed missing = Result.ok out)
    (hinv : SlowInv s.t rows P L R dw.terms_todo.val dw.names.val needed missing) :
    SameWalk dw out.1 ∧ SlowInv s.t rows P L R out.1.terms_todo.val out.1.names.val out.2.2.1 out.2.2.2 := by
  have hmeta : ∀ x, x ∈ declMeta d → P x := fun x hx => hstep n0 d x hn0 hrow (.inr (.inl hx))
  unfold inductive.dependencies.DependencyWalk.declaration_resolving at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hinv1 : SlowInv s.t rows P L R v.val dw.names.val needed missing := by
    rw [vpush_val hv]; exact hinv.push_root hn0 hrow (by simp [declRoots])
  cases hk : d.kind with
  | Definition value hints =>
    rw [hk] at h
    dsimp only at h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨SameWalk.refl _, ?_⟩
    rw [vpush_val hv1]
    exact hinv1.push_root hn0 hrow (by simp [declRoots, hk])
  | Inductive i i1 ctors b b1 i2 all i3 i4 =>
    rw [hk] at h
    dsimp only at h
    obtain ⟨⟨dw1, d1, s1, n1, m1⟩, h0, h1⟩ := bind_eq_ok h
    obtain ⟨-, htodo0, hsame0, hinv0⟩ := decl_loop0_spec (t := s.t) (rows := rows) (L := L) hPR
      { dw with terms_todo := v } s d seen needed missing i i1 ctors b b1 i2 all i3 i4 0#usize _ h0
      (fun x hx => hmeta x (by simp [declMeta, hk, hx])) hinv1
    simp only [Aeneas.Std.uncurry_apply_pair] at h1
    obtain ⟨-, hsame1, hinv2⟩ := decl_loop1_spec (t := s.t) (rows := rows) (L := L) hPR
      dw1 s d1 s1 n1 m1 i i1 ctors b b1 i2 all i3 i4 0#usize _ h1
      (fun x hx => hmeta x (by simp [declMeta, hk, hx])) hinv0
    exact ⟨(SameWalk.refl _ |>.trans (show SameWalk dw { dw with terms_todo := v } from ⟨rfl, rfl, rfl⟩)).trans
      (hsame0.trans hsame1), hinv2⟩
  | Constructor induct a c =>
    rw [hk] at h
    dsimp only at h
    obtain ⟨⟨v1, s1, n1, m1⟩, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨⟨rfl, rfl, rfl⟩, hinv1.record hPR hr (hmeta _ (by simp [declMeta, hk]))⟩
  | Recursor i i1 i2 i3 rules b induct =>
    rw [hk] at h
    dsimp only at h
    obtain ⟨⟨v1, s1, n1, m1⟩, hr, h⟩ := bind_eq_ok h
    have hinv2 := hinv1.record hPR hr (hmeta _ (by simp [declMeta, hk]))
    obtain ⟨hsame, hinv3⟩ := decl_loop2_spec (t := s.t) (L := L) hPR hn0 hrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      (fun r hr => ⟨hmeta _ (by simp [declMeta, hk]; exact .inr ⟨r, hr, rfl⟩),
        by simp [declRoots, hk]; exact .inr ⟨r, hr, rfl⟩⟩) hinv2
    exact ⟨(show SameWalk dw { dw with terms_todo := v, names := v1 } from ⟨rfl, rfl, rfl⟩).trans hsame, hinv3⟩
  | Quot kind =>
    rw [hk] at h
    dsimp only at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨⟨v1, s1, n1, m1⟩, hr, h⟩ := bind_eq_ok h
    have hinv2 : SlowInv s.t rows P L R v.val v1.val n1 m1 := by
      cases o with
      | none => cases Result.ok_injective hr; exact hinv1
      | some x => exact hinv1.record hPR hr (hstep n0 d x hn0 hrow (.inr (.inr ⟨kind, hk, .inl ho⟩)))
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨sk, hsk, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      split at h
      · rename_i htrue
        have hli := quot_kind_lift_or_ind hsk hb hb1 htrue
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        cases o1 with
        | none => cases Result.ok_injective h; exact ⟨⟨rfl, rfl, rfl⟩, hinv2⟩
        | some y =>
          obtain ⟨⟨v2, s2, n2, m2⟩, hr2, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨⟨rfl, rfl, rfl⟩, hinv2.record hPR hr2
            (hstep n0 d y hn0 hrow (.inr (.inr ⟨kind, hk, .inr ⟨hli, ho1⟩⟩)))⟩
      · cases Result.ok_injective h; exact ⟨⟨rfl, rfl, rfl⟩, hinv2⟩
    · cases Result.ok_injective h; exact ⟨⟨rfl, rfl, rfl⟩, hinv2⟩
  | Axiom | Opaque =>
    rw [hk] at h
    dsimp only at h
    cases Result.ok_injective h
    exact ⟨⟨rfl, rfl, rfl⟩, hinv1⟩

/-- With nothing missing, every collected name is accounted for. -/
private theorem ResInv.done {L : List U32} {R : U32 → Prop} {needed : NameSet} {missing : Usize}
    (h : ResInv L R needed missing) (h0 : missing = 0#usize) : ∀ n ∈ L, R n := by
  intro n hn
  rcases h.2 n hn with hm | hr
  · exfalso
    have hc : card needed = 0 := by rw [← h.1, h0]; rfl
    have hk : n ∈ keysOf needed := mem_keysOf.mp hm
    have : (keysOf needed).length = 0 := by simpa [keysOf, card] using hc
    rw [List.length_eq_zero_iff] at this
    rw [this] at hk
    cases hk
  · exact hr

/-- Seeding the walk with the formers (`dependencies.rs:271-278`). -/
private theorem loop6_spec {P : U32 → Prop} (inds : Slice inductive.Ind) (hP : ∀ x ∈ inds.val, P x.d.name) :
    ∀ dw i seen out, inductive.dependencies.check_loop6 inds dw i seen = Result.ok out →
      (∀ x ∈ dw.names.val, P x) →
      (∀ x ∈ out.1.names.val, P x) ∧ out.1.terms_todo = dw.terms_todo ∧ SameWalk dw out.1 := by
  partial_induct inductive.dependencies.check_loop6
  intro loop ih dw i seen out h hnames
  dsimp only at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨i3, -, h⟩ := bind_eq_ok h
    refine ih { dw with names := v } i3 s1 out h ?_
    intro y hy
    cases b with
    | true =>
      simp only [↓reduceIte] at hv
      rw [vpush_val hv] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hnames y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hP x (slice_mem hx)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      cases Result.ok_injective hv
      exact hnames y hy
  · cases Result.ok_injective h
    exact ⟨hnames, rfl, SameWalk.refl _⟩

/-- Seeding the walk with the constructors (`dependencies.rs:279-286`). -/
private theorem loop7_spec {P : U32 → Prop} (ctors : Slice inductive.Ctor) (hP : ∀ x ∈ ctors.val, P x.d.name) :
    ∀ dw i seen out, inductive.dependencies.check_loop7 ctors dw i seen = Result.ok out →
      (∀ x ∈ dw.names.val, P x) →
      (∀ x ∈ out.1.names.val, P x) ∧ out.1.terms_todo = dw.terms_todo ∧ SameWalk dw out.1 := by
  partial_induct inductive.dependencies.check_loop7
  intro loop ih dw i seen out h hnames
  dsimp only at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨i3, -, h⟩ := bind_eq_ok h
    refine ih { dw with names := v } i3 s1 out h ?_
    intro y hy
    cases b with
    | true =>
      simp only [↓reduceIte] at hv
      rw [vpush_val hv] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hnames y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hP x (slice_mem hx)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      cases Result.ok_injective hv
      exact hnames y hy
  · cases Result.ok_injective h
    exact ⟨hnames, rfl, SameWalk.refl _⟩

/-- The expansion loop (`dependencies.rs:287-298`) succeeds only once nothing is missing. -/
private theorem loop8_spec {s : parse.Input} {rows : U32 → Option env.Decl} {known : nbe.Known}
    {P : U32 → Prop} {L : List U32} {R : U32 → Prop}
    (hstep : ∀ n raw m, P n → rows n = some raw → DependencyRowName s known raw m → P m)
    (hPR : ∀ n, P n → R n) (henv : EnvRows s.env rows)
    (SN : Array (Option U32) 3#usize) (CN : Array (Option U32) 2#usize)
    (hSNv : SN.val = recursorStringDependencies known) (hCNv : CN.val = recursorCharacterDependencies known)
    (wf : TermStoreWF s.t.scope) (cells : TermCellsDecode s.t.scope) (inds : Slice inductive.Ind) :
    ∀ inp kn natives sn cn dw i1 needed missing names seen next t t1 t2 out,
      inductive.dependencies.check_loop8 inds inp kn natives sn cn dw i1 needed missing names seen next t t1 t2 =
        Result.ok out →
      inp = s → dw.terms = s.t → dw.string_names = SN → dw.character_names = CN →
      SlowInv s.t rows P L R dw.terms_todo.val dw.names.val needed missing →
      out = Sum.inl () → ∀ n ∈ L, R n := by
  partial_induct inductive.dependencies.check_loop8
  intro loop ih inp kn natives sn cn dw i1 needed missing names seen next t t1 t2 out h hinp hterms hSN hCN hinv hout
  subst hinp
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨st1, hst1, h⟩ := bind_eq_ok h
  split at hst
  · dsimp only at hst
    split at hst
    · obtain ⟨nm, hname, hst⟩ := bind_eq_ok hst
      obtain ⟨next1, -, hst⟩ := bind_eq_ok hst
      obtain ⟨m, hm, hst⟩ := bind_eq_ok hst
      obtain ⟨o, ho, hst⟩ := bind_eq_ok hst
      have hP : P nm := hinv.2.1 nm (vec_mem hname)
      have hrows : o = rows nm := by
        have := henv.map nm
        unfold env.Environment.impl.decls at hm
        cases Result.ok_injective hm
        unfold lookupDeclInMap at this
        exact Result.ok_injective (ho.symm.trans this)
      cases o with
      | none =>
        cases Result.ok_injective hst
        simp only at hst1
        cases Result.ok_injective hst1
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl hterms hSN hCN hinv hout
      | some d =>
        obtain ⟨d1, hd1, hst⟩ := bind_eq_ok hst
        have hd : rows nm = some d1 := by
          simp only [lift] at hd1
          cases Result.ok_injective hd1
          exact hrows.symm
        obtain ⟨⟨walk, s1, n1, m1⟩, hdecl, hst⟩ := bind_eq_ok hst
        obtain ⟨hsame, hinv1⟩ := declaration_resolving_spec hstep hPR hP hd hdecl hinv
        simp only [Aeneas.Std.uncurry_apply_pair] at hst
        split at hst
        · rename_i hzero
          exact ResInv.done hinv1.1 hzero
        · obtain ⟨⟨walk1, s2, n2, m2⟩, hres, hst⟩ := bind_eq_ok hst
          cases Result.ok_injective hst
          simp only at hst1
          cases Result.ok_injective hst1
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          obtain ⟨hterms2, hSN2, hCN2, hinv2⟩ := expressions_resolving_spec hstep hPR SN CN hSNv hCNv wf cells
            _ _ _ _ _ hres (hsame.1.trans hterms) (hsame.2.1.trans hSN) (hsame.2.2.trans hCN) hinv1
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl hterms2 hSN2 hCN2 hinv2 hout
    · cases Result.ok_injective hst
      simp only at hst1
      split at hst1
      · rename_i hzero
        exact ResInv.done hinv.1 hzero
      · obtain ⟨s2, -, hst1⟩ := bind_eq_ok hst1
        have herr : ∃ e, st1 = Sum.inr (Sum.inr e) := by
          split at hst1
          · exact ⟨_, (Result.ok_injective hst1).symm⟩
          · obtain ⟨e, -, hst1⟩ := bind_eq_ok hst1
            exact ⟨_, (Result.ok_injective hst1).symm⟩
        obtain ⟨e, rfl⟩ := herr
        subst hout
        simp only at h
        cases Result.ok_injective h
  · cases Result.ok_injective hst
    simp only at hst1
    split at hst1
    · rename_i hzero
      exact ResInv.done hinv.1 hzero
    · obtain ⟨s2, -, hst1⟩ := bind_eq_ok hst1
      have herr : ∃ e, st1 = Sum.inr (Sum.inr e) := by
        split at hst1
        · exact ⟨_, (Result.ok_injective hst1).symm⟩
        · obtain ⟨e, -, hst1⟩ := bind_eq_ok hst1
          exact ⟨_, (Result.ok_injective hst1).symm⟩
      obtain ⟨e, rfl⟩ := herr
      subst hout
      simp only at h
      cases Result.ok_injective h

/-! ### Assembly -/

private theorem empty_set {s : NameSet}
    (h : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default U32
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok s) : ∀ q, setMem s q = false := by
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h
  simp only [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    bind_ok] at h
  cases Result.ok_injective h
  intro q
  simp [setMem, fmLook, KernelModel.FiniteMap.empty]

/-- The roots the first walk starts from. -/
private def recRoots (d : env.Decl) : List U32 :=
  d.ty :: (match d.kind with
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
    | _ => [])

private theorem recursor_syntax_loop_spec (rules : alloc.vec.Vec env.Rule) :
    ∀ dw i out, inductive.dependencies.DependencyWalk.recursor_syntax_loop dw rules i = Result.ok out →
      (∀ y ∈ dw.terms_todo.val, y ∈ out.terms_todo.val) ∧
      (∀ j r, i.val ≤ j → rules.val[j]? = some r → r.rhs ∈ out.terms_todo.val) ∧
      out = { dw with terms_todo := out.terms_todo } := by
  partial_induct inductive.dependencies.DependencyWalk.recursor_syntax_loop
  intro loop ih dw i out h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2v : i2.val = i.val + 1 := by
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
        have : rules.val.length ≤ Usize.max := rules.property
        have := hlt; simp only [alloc.vec.Vec.len, UScalar.lt_equiv] at this; simp; scalar_tac)
    obtain ⟨hk, hall, hout⟩ := ih _ _ _ h
    have hrv : rules.val[i.val]? = some r := by
      rw [alloc.vec.Vec.index_slice_index] at hr
      obtain ⟨hi, rfl⟩ := Leap.Refinement.Models.vec_index_val hr
      exact List.getElem?_eq_getElem hi
    refine ⟨fun y hy => hk y (by rw [vpush_val hv]; exact List.mem_append_left _ hy), fun j r' hj hr' => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact hall j r' (by omega) hr'
      · rw [hrv] at hr'; cases hr'
        exact hk _ (by rw [vpush_val hv]; simp)
    · rw [hout]
  · rename_i hge
    cases Result.ok_injective h
    refine ⟨fun y hy => hy, fun j r hj hr => ?_, rfl⟩
    have : rules.val.length ≤ i.val := by
      have := hge; simp only [alloc.vec.Vec.len, UScalar.lt_equiv] at this; scalar_tac
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at hr
    cases hr

private theorem recursor_syntax_spec {dw out : inductive.dependencies.DependencyWalk} {d : env.Decl}
    (h : inductive.dependencies.DependencyWalk.recursor_syntax dw d = Result.ok out) :
    (∀ y ∈ dw.terms_todo.val, y ∈ out.terms_todo.val) ∧ (∀ r ∈ recRoots d, r ∈ out.terms_todo.val) ∧
      out = { dw with terms_todo := out.terms_todo } := by
  unfold inductive.dependencies.DependencyWalk.recursor_syntax at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases hk : d.kind with
  | Recursor a b c e rules f g =>
    rw [hk] at h
    obtain ⟨hkeep, hall, hout⟩ := recursor_syntax_loop_spec rules _ _ _ h
    refine ⟨fun y hy => hkeep y (by rw [vpush_val hv]; exact List.mem_append_left _ hy), fun r hr => ?_, hout⟩
    simp only [recRoots, hk, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨r', hr', rfl⟩
    · exact hkeep _ (by rw [vpush_val hv]; simp)
    · obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hr'
      exact hall j r' (Nat.zero_le _) (by rw [List.getElem?_eq_getElem hj, hjr])
  | _ =>
    rw [hk] at h
    cases Result.ok_injective h
    refine ⟨fun y hy => by rw [vpush_val hv]; exact List.mem_append_left _ hy, fun r hr => ?_, rfl⟩
    simp only [recRoots, hk, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; rw [vpush_val hv]; simp

private theorem loop0_spec (recs : Slice env.Decl) :
    ∀ dw i out, inductive.dependencies.check_loop0 recs dw i = Result.ok out →
      (∀ y ∈ dw.terms_todo.val, y ∈ out.terms_todo.val) ∧
      (∀ j d, i.val ≤ j → recs.val[j]? = some d → ∀ r ∈ recRoots d, r ∈ out.terms_todo.val) ∧
      out = { dw with terms_todo := out.terms_todo } := by
  partial_induct inductive.dependencies.check_loop0
  intro loop ih dw i out h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2v : i2.val = i.val + 1 := by
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by
        have : recs.val.length ≤ Usize.max := recs.property
        have := hlt; simp only [Slice.len, UScalar.lt_equiv] at this; simp; scalar_tac)
    obtain ⟨hk1, hroots1, hw'⟩ := recursor_syntax_spec hw
    obtain ⟨hk, hall, hout⟩ := ih _ _ _ h
    obtain ⟨hlt', rfl⟩ := Leap.Refinement.Models.slice_index_val hd
    refine ⟨fun y hy => hk y (hk1 y hy), fun j d' hj hd' r hr => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact hall j d' (by omega) hd' r hr
      · rw [List.getElem?_eq_getElem hlt'] at hd'; cases hd'
        exact hk r (hroots1 r hr)
    · rw [hout, hw']
  · rename_i hge
    cases Result.ok_injective h
    refine ⟨fun y hy => hy, fun j d hj hd => ?_, rfl⟩
    have : recs.val.length ≤ i.val := by
      have := hge; simp only [Slice.len, UScalar.lt_equiv] at this; scalar_tac
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at hd
    cases hd

/-- The first walk ends with nothing pending. -/
private theorem expressions_empty :
    ∀ dw out, inductive.dependencies.DependencyWalk.expressions_loop dw = Result.ok out →
      out.terms_todo.val = [] ∧ SameWalk dw out := by
  partial_induct inductive.dependencies.DependencyWalk.expressions_loop
  intro loop ih dw out h
  obtain ⟨⟨o, v⟩, hpop, h⟩ := bind_eq_ok h
  rcases vpop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, -⟩
  · cases Result.ok_injective h
    exact ⟨hnil, ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨⟨b, hs⟩, -, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    obtain ⟨h1, h2⟩ := ih _ _ h
    exact ⟨h1, (show SameWalk dw { dw with seen := hs, terms_todo := v } from ⟨rfl, rfl, rfl⟩).trans h2⟩
  | true =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨x1, x2, x3⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨h1, h2⟩ := ih _ _ h
    exact ⟨h1, (show SameWalk dw { dw with seen := x1, terms_todo := x2, names := x3 } from ⟨rfl, rfl, rfl⟩).trans h2⟩

/-- With nothing pending, every node below a root has emitted its names. -/
private theorem ExprInv.closed {t : term.Terms} {SN CN : List (Option U32)} {R : List U32} {seen : NameSet}
    {names : List U32} (hinv : ExprInv t SN CN R seen ([] : List U32) names) {r u : U32} (hr : r ∈ R)
    (hb : NodeBelow (termCell t.scope) r u) : setMem seen u = true := by
  induction hb with
  | root => exact (hinv.2 r hr).resolve_right (by simp)
  | child _ hx hc ih => exact ((hinv.1 _ ih).2 _ _ hx hc).resolve_right (by simp)

theorem recursor_dependency_walk_sound : RecursorDependencyWalkSound := by
  intro s rows known inds ctors recs P hrep hind hctor hstep hcheck d hd e he n hn
  have wf : TermStoreWF s.t.scope := hrep.terms.store.terms.store
  have cells : TermCellsDecode s.t.scope := hrep.terms.store.cellsDecode
  let R : U32 → Prop := fun n => DirectNativeOrRec known recs n ∨ P n
  have hPR : ∀ n, P n → R n := fun n h => .inr h
  unfold inductive.dependencies.check at hcheck
  obtain ⟨⟨natives, SN, CN⟩, hnm, h⟩ := bind_eq_ok hcheck
  unfold nbe.recursor_dependency_names at hnm
  have hnm' := Result.ok_injective hnm
  simp only [Prod.mk.injEq] at hnm'
  obtain ⟨hnat, hSN, hCN⟩ := hnm'
  have hNv : natives.val = recursorNativeDependencies known := by rw [← hnat]; rfl
  have hSNv : SN.val = recursorStringDependencies known := by rw [← hSN]; rfl
  have hCNv : CN.val = recursorCharacterDependencies known := by rw [← hCN]; rfl
  obtain ⟨hs0, hhs0, h⟩ := bind_eq_ok h
  obtain ⟨dw, hdw, h⟩ := bind_eq_ok h
  obtain ⟨walk, hwalk, h⟩ := bind_eq_ok h
  obtain ⟨needed0, hneeded0, h⟩ := bind_eq_ok h
  obtain ⟨⟨names, v⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨⟨needed1, missing1⟩, hl1, h⟩ := bind_eq_ok h
  obtain ⟨⟨needed2, missing2⟩, hl2, h⟩ := bind_eq_ok h
  obtain ⟨⟨needed3, missing3⟩, hl3, h⟩ := bind_eq_ok h
  obtain ⟨⟨needed4, missing4⟩, hl4, h⟩ := bind_eq_ok h
  obtain ⟨⟨needed5, missing5⟩, hl5, h⟩ := bind_eq_ok h
  -- the first walk
  obtain ⟨-, hroots, hdw'⟩ := loop0_spec recs _ _ _ hdw
  have hseen0 := empty_set hhs0
  let RL := recs.val.flatMap recRoots
  have hinv0 : ExprInv s.t SN.val CN.val RL
      dw.seen dw.terms_todo.val dw.names.val := by
    rw [hdw']
    refine ⟨fun u hu => by simp [hseen0] at hu, fun r hr => .inr ?_⟩
    obtain ⟨d', hd', hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd'
    exact hroots j d' (Nat.zero_le _) (by rw [List.getElem?_eq_getElem hj, hjd]) r hr'
  obtain ⟨hrt, hinv1⟩ := expressions_spec s.t SN CN RL wf cells _ _ hwalk (by rw [hdw']) (by rw [hdw']) (by rw [hdw']) hinv0
  obtain ⟨hwalk_todo, hwalk_same⟩ := expressions_empty _ _ hwalk
  -- `n` is among the collected names
  unfold core.mem.take at htake
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  have hnL : n ∈ walk.names.val := by
    obtain ⟨u, hb, hown⟩ := dependencyTermName_own hn
    rw [← hSNv, ← hCNv] at hown
    have hrRL : e ∈ RL := List.mem_flatMap.mpr ⟨d, hd, he⟩
    exact (hinv1.1 u (hinv1.closed hrRL hb)).1 n hown
  -- the direct resolutions
  have hc0 : Counted needed0 0#usize := by
    unfold Counted card
    unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hneeded0
    simp only [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok] at hneeded0
    cases Result.ok_injective hneeded0
    rfl
  obtain ⟨hc1, hmem1⟩ := loop1_spec walk.names _ _ _ _ hl1 hc0 (fun j x hj _ => absurd hj (by simp))
  have hres1 : ResInv walk.names.val R needed1 missing1 := ⟨hc1, fun n hn => .inl (hmem1 n hn)⟩
  have hres2 := loop2_spec (L := walk.names.val) (R := R) _ (fun x hx => .inl (.inl (hNv ▸ hx))) _ _ _ _ hl2 hres1
  have hres3 := loop3_spec (L := walk.names.val) (R := R) recs
    (fun d' hd' => .inl (.inr (List.mem_map.mpr ⟨d', hd', rfl⟩))) _ _ _ _ hl3 hres2
  have hres4 := loop4_spec (L := walk.names.val) (R := R) inds (fun x hx => hPR _ (hind x hx)) _ _ _ _ hl4 hres3
  have hres5 := loop5_spec (L := walk.names.val) (R := R) ctors (fun x hx => hPR _ (hctor x hx)) _ _ _ _ hl5 hres4
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hzero
    exact hres5.done hzero n hnL
  -- the expansion from the formers and constructors
  obtain ⟨hs1, -, h⟩ := bind_eq_ok h
  obtain ⟨sn0, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨dw1, sn1⟩, hl6, h⟩ := bind_eq_ok h
  obtain ⟨⟨dw2, i, sn2⟩, hl7, h⟩ := bind_eq_ok h
  obtain ⟨st, hl8, h⟩ := bind_eq_ok h
  obtain ⟨hP6, htodo6, hsame6⟩ := loop6_spec inds hind _ _ _ _ hl6 (by simp [alloc.vec.Vec.new])
  obtain ⟨hP7, htodo7, hsame7⟩ := loop7_spec ctors hctor _ _ _ _ hl7 hP6
  have hst : st = Sum.inl () := by
    cases st with
    | inl u => rfl
    | inr s1 =>
      exfalso
      cases s1 with
      | inl e1 => cases (Result.ok_injective h)
      | inr e1 => cases (Result.ok_injective h)
  have hsame := hsame6.trans hsame7
  have hdwSN : dw.string_names = SN := by rw [hdw']
  have hdwCN : dw.character_names = CN := by rw [hdw']
  refine loop8_spec hstep hPR hrep.envRows SN CN hSNv hCNv wf cells inds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl8 rfl
    (hsame.1.trans hrt) (hsame.2.1.trans (hwalk_same.2.1.trans hdwSN))
    (hsame.2.2.trans (hwalk_same.2.2.trans hdwCN)) ⟨hres5, hP7, ?_⟩ hst n hnL
  rw [htodo7, htodo6]
  simp [hwalk_todo]

end Layered.Stateful

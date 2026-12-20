import Layered.Check.HasOcc
import Layered.Check.Iter
import Layered.Check.EnvOKSteps

/-!
# Independence of Earlier Recursive Fields

`inductive::independent` (`inductive.rs:427-463`) refuses a term that mentions one of the given
field locals, skipping subterms whose free locals all lie below the least of them. An accepted check
certifies that the decoded term mentions none of the locals.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- The free local `i` occurs in a term. -/
def FreeIn (i : U32) : RawTerm → Prop
  | .free v => v = i
  | .app f a | .lam f a | .pi f a => FreeIn i f ∨ FreeIn i a
  | .letE t v b => FreeIn i t ∨ FreeIn i v ∨ FreeIn i b
  | .proj _ _ s => FreeIn i s
  | _ => False

theorem freeIn_lt {i : U32} : ∀ {raw : RawTerm}, FreeIn i raw → i.val < raw.freeBound
  | .free v, h => by simp only [FreeIn] at h; subst h; simp [RawTerm.freeBound]
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [FreeIn] at h
    simp only [RawTerm.freeBound]
    rcases h with h | h
    · have := freeIn_lt h; omega
    · have := freeIn_lt h; omega
  | .letE t v b, h => by
    simp only [FreeIn] at h
    simp only [RawTerm.freeBound]
    rcases h with h | h | h
    · have := freeIn_lt h; omega
    · have := freeIn_lt h; omega
    · have := freeIn_lt h; omega
  | .proj _ _ s, h => by simp only [FreeIn] at h; simpa [RawTerm.freeBound] using freeIn_lt h
  | .bound _, h | .sort _, h | .const _ _, h | .natLit _, h | .strLit _, h => by simp [FreeIn] at h

/-- A node is no free local among `idxs`. -/
def FreeClean (idxs : List U32) : expr_ast.Node → Prop
  | .Free i => i ∉ idxs
  | _ => True

/-- A handle the walk skips: `Storage::free_at` bounds its free locals by `first`. -/
def FreeAtMost (s : scope_backend.Storage) (first x : U32) : Prop :=
  ∃ i, scope_backend.Storage.free_at s x = Result.ok i ∧ i.val ≤ first.val

/-- A set of handles each either skipped (`B`) or a node that is not one of `idxs` with its children in
the set. -/
def IndepClosed (N : Nat → Option expr_ast.Node) (B : U32 → Prop) (idxs : List U32) (F : U32 → Prop) :
    Prop :=
  ∀ x, F x → B x ∨ ∃ n, N x.val = some n ∧ FreeClean idxs n ∧ ∀ c ∈ nodeChildren n, F c

theorem indepClosed_no_free {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hok : TermStoreOK L s) {first : U32} {idxs : List U32} {F : U32 → Prop}
    (hF : IndepClosed (termCell s) (FreeAtMost s first) idxs F) (hmin : ∀ i ∈ idxs, first.val ≤ i.val) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (termCell s) x raw → F x → ∀ i ∈ idxs, ¬ FreeIn i raw := by
  have pruned : ∀ {x : U32} {raw : RawTerm},
      RawTermDenotes (termCell s) x raw → FreeAtMost s first x →
      ∀ i ∈ idxs, ¬ FreeIn i raw := fun {x} {raw} hr hfa i hi h => by
    obtain ⟨i', hi', hle⟩ := hfa
    have h1 : raw.freeBound = i'.val := free_at_freeBound hok hi' raw hr
    have h2 := freeIn_lt h
    have h3 := hmin i hi
    omega
  intro x raw hr
  induction hr with
  | bound hc => intro _ _ _ h; simp [FreeIn] at h
  | sort hc => intro _ _ _ h; simp [FreeIn] at h
  | const hc => intro _ _ _ h; simp [FreeIn] at h
  | natLit hc => intro _ _ _ h; simp [FreeIn] at h
  | strLit hc => intro _ _ _ h; simp [FreeIn] at h
  | free hc =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, hcl, -⟩
    · exact pruned (.free hc) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      simp only [FreeIn] at h
      subst h
      exact hcl hi
  | app hc h1 h2 ih1 ih2 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.app hc h1 h2) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
  | lam hc h1 h2 ih1 ih2 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.lam hc h1 h2) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
  | pi hc h1 h2 ih1 ih2 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.pi hc h1 h2) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
  | letE hc h1 h2 h3 ih1 ih2 ih3 =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.letE hc h1 h2 h3) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      rcases h with h | h | h
      · exact ih1 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih2 (hch _ (by simp [nodeChildren])) i hi h
      · exact ih3 (hch _ (by simp [nodeChildren])) i hi h
  | proj hc h1 ih =>
    intro hx i hi h
    rcases hF _ hx with ⟨m, hm, hle⟩ | ⟨n, hn, -, hch⟩
    · exact pruned (.proj hc h1) ⟨m, hm, hle⟩ i hi h
    · rw [hc] at hn; cases hn
      exact ih (hch _ (by simp [nodeChildren])) i hi h

/-- The walk's invariant: every seen node is clean, and its children are seen, still to visit, or
skipped (`B`). -/
def IndepWalkOK (N : Nat → Option expr_ast.Node) (B : U32 → Prop) (idxs : List U32)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, N x.val = some n ∧ FreeClean idxs n ∧ ∀ c ∈ nodeChildren n,
    SetMem seen c ∨ c ∈ todo ∨ B c

private theorem vec_pop_spec' {v v' : alloc.vec.Vec U32} {o : Option U32}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v')) :
    (o = none ∧ v.val = []) ∨ ∃ e, o = some e ∧ v.val = v'.val ++ [e] := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rcases List.eq_nil_or_concat v.val with hv | ⟨l, e, hv⟩
  · exact .inl ⟨by rw [hv]; rfl, hv⟩
  · refine .inr ⟨e, by rw [hv]; simp, ?_⟩
    simp only [alloc.vec.Vec.from_val]
    rw [hv]
    simp

/-- The walk of `inductive::independent` keeps its invariant. A `TermStoreOK` store, not only `TermStoreWF`:
`view_node` reads a `Const`/`Nat`/`Str` tag without decoding its payload, so only full cell decoding makes
every visited leaf a `termCell`. -/
private theorem independent_loop_ok {L : verified_arena.Arena level_ast.Univ} :
    ∀ (todo : alloc.vec.Vec U32) (t : term.Terms) (e : U32) (indices : alloc.vec.Vec U32) (first : U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) r,
      inductive.independent_loop todo t e indices first seen = Result.ok r → r = Sum.inl () →
      TermStoreOK L t.scope →
      IndepWalkOK (termCell t.scope) (FreeAtMost t.scope first) indices.val seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        IndepClosed (termCell t.scope) (FreeAtMost t.scope first) indices.val F := by
  partial_induct inductive.independent_loop
  intro loop ih todo t e indices first seen r h hr hw hinv
  beta_reduce at h
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have closeF : ∀ (F : U32 → Prop), IndepClosed (termCell t.scope) (FreeAtMost t.scope first)
      indices.val F → IndepClosed (termCell t.scope) (FreeAtMost t.scope first) indices.val
        (fun x => F x ∨ FreeAtMost t.scope first x) := by
    intro F hF x hx
    rcases hx with hx | hx
    · rcases hF x hx with h1 | ⟨n, hn, hc, hch⟩
      · exact .inl h1
      · exact .inr ⟨n, hn, hc, fun c hc' => .inl (hch c hc')⟩
    · exact .inl hx
  rcases vec_pop_spec' hpop with ⟨rfl, hnil⟩ | ⟨e1, rfl, hsplit⟩
  · refine ⟨fun x => SetMem seen x ∨ FreeAtMost t.scope first x,
      fun x hx => .inl hx, by simp [hnil], fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨n, hn, hc, hch⟩ := hinv x hx
      refine .inr ⟨n, hn, hc, fun c hc' => ?_⟩
      rcases hch c hc' with h1 | h1 | h1
      · exact .inl h1
      · simp [hnil] at h1
      · exact .inr h1
    · exact .inl hx
  dsimp only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have finish : ∀ (todo2 : alloc.vec.Vec U32)
      (seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      loop todo2 t e indices first seen1 = ok r →
      IndepWalkOK (termCell t.scope) (FreeAtMost t.scope first) indices.val seen1 todo2.val →
      (∀ x ∈ todo1.val, x ∈ todo2.val) → (∀ x, SetMem seen x → SetMem seen1 x) →
      (SetMem seen1 e1 ∨ FreeAtMost t.scope first e1) →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        IndepClosed (termCell t.scope) (FreeAtMost t.scope first) indices.val F := by
    intro todo2 seen1 hl hw2 hsub hseen he1
    obtain ⟨F, hF1, hF2, hF3⟩ := ih _ _ _ _ _ _ _ hl hr hw hw2
    refine ⟨fun x => F x ∨ FreeAtMost t.scope first x,
      fun x hx => .inl (hF1 x (hseen x hx)), fun x hx => ?_, closeF F hF3⟩
    rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (hF2 x (hsub x hx))
    · simp only [List.mem_singleton] at hx
      subst hx
      rcases he1 with he1 | he1
      · exact .inl (hF1 _ he1)
      · exact .inr he1
  have hold : ∀ (seen1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (extra : List U32), (∀ x, SetMem seen x → SetMem seen1 x) →
      (SetMem seen1 e1 ∨ FreeAtMost t.scope first e1) →
      ∀ x, SetMem seen x → ∃ n, termCell t.scope x.val = some n ∧ FreeClean indices.val n ∧
        ∀ c ∈ nodeChildren n, SetMem seen1 c ∨ c ∈ todo1.val ++ extra ∨
          FreeAtMost t.scope first c := by
    intro seen1 extra hseen he1 x hx
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    refine ⟨n, hn, hc, fun c hc' => ?_⟩
    rcases hch c hc' with h1 | h1 | h1
    · exact .inl (hseen c h1)
    · rw [hsplit] at h1
      rcases List.mem_append.mp h1 with h2 | h2
      · exact .inr (.inl (List.mem_append_left _ h2))
      · simp only [List.mem_singleton] at h2
        subst h2
        rcases he1 with he1 | he1
        · exact .inl he1
        · exact .inr (.inr he1)
    · exact .inr (.inr h1)
  by_cases hle : m ≤ first
  · simp only [hle, ite_true] at h
    have hpr : FreeAtMost t.scope first e1 := ⟨m, hm, hle⟩
    unwind h
    refine finish _ _ h (fun x hx => ?_) (fun _ hx => hx) (fun _ hx => hx) (.inr hpr)
    obtain ⟨n, hn, hc, hch⟩ := hold seen [] (fun _ hx => hx) (.inr hpr) x hx
    exact ⟨n, hn, hc, fun c hc' => by simpa using hch c hc'⟩
  simp only [hle, ite_false, Aeneas.Std.bind_assoc] at h
  obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨_, hbf, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
  have he1 : SetMem seen1 e1 := (hmem e1).mpr (.inl rfl)
  have hsub1 : ∀ x, SetMem seen x → SetMem seen1 x := fun x hx => (hmem x).mpr (.inr hx)
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  by_cases hb : b = true
  · simp only [hb, ↓reduceIte] at h
    peel h as ⟨nv, hview⟩
    have hbnd : e1.val < termLen t.scope := by
      unfold scope_backend.Storage.free_at at hm
      simp only [lift, bind_ok] at hm
      obtain ⟨_, hpacked, _⟩ := bind_eq_ok hm
      have hc := hw.store.packed.arenaCell_of_packed_uncached hpacked
      rw [cast_usize_val] at hc
      exact hw.store.packed.some_lt hc
    obtain ⟨raw, hraw⟩ := hw.decodes e1 hbnd
    obtain ⟨n, hcell⟩ := rawTermDenotes_cell hraw
    have hnode := view_node_cell hw.store.packed hw.store.extra hview hcell
    have visit (todo2 : alloc.vec.Vec U32) (hl : loop todo2 t e indices first seen1 = ok r)
        (hv : todo2.val = todo1.val ++ nodeChildren n) (hc : FreeClean indices.val n) := by
      refine finish todo2 seen1 hl (fun x hx => ?_) (fun x hx => hv ▸ List.mem_append_left _ hx)
        hsub1 (.inl he1)
      rw [hv]
      rcases (hmem x).mp hx with rfl | hx
      · exact ⟨n, hcell, hc, fun c hchild => .inr (.inl (List.mem_append_right _ hchild))⟩
      · exact hold seen1 _ hsub1 (.inl he1) x hx
    cases nv with
    | App a b | Lam a b | Pi a b =>
      subst n
      peel h as ⟨todo2, hpA⟩
      peel h as ⟨todo3, hpB⟩
      unwind h
      exact visit todo3 h (by
        rw [Layered.Nbe.vec_push hpB, Layered.Nbe.vec_push hpA, List.append_assoc]
        rfl) trivial
    | Let a b c =>
      subst n
      peel h as ⟨todo2, hpA⟩
      peel h as ⟨todo3, hpB⟩
      peel h as ⟨todo4, hpC⟩
      unwind h
      exact visit todo4 h (by
        rw [Layered.Nbe.vec_push hpC, Layered.Nbe.vec_push hpB, Layered.Nbe.vec_push hpA]
        simp only [List.append_assoc, nodeChildren, List.singleton_append]
        rfl) trivial
    | Proj owner i a =>
      subst n
      peel h as ⟨todo2, hpA⟩
      unwind h
      exact visit todo2 h (Layered.Nbe.vec_push hpA) trivial
    | Free i =>
      subst n
      peel h as ⟨found, hfound⟩
      by_cases hf : found = true
      · rw [ite_eq_left hf] at h
        unwind h
        cases Result.ok_injective h
        cases hr
      · rw [ite_eq_right hf] at h
        unwind h
        have hclean : i ∉ indices.deref.val := fun hi => hf ((contains_val hfound).trans (decide_eq_true hi))
        exact visit todo1 h (List.append_nil _).symm (by simpa [FreeClean, alloc.vec.Vec.deref] using hclean)
    | Const owner empty =>
      obtain ⟨_, _, us, _, _, _, rfl, _⟩ := hnode
      unwind h
      exact visit todo1 h (List.append_nil _).symm trivial
    | Nat | Str =>
      obtain ⟨_, rfl⟩ := hnode
      unwind h
      exact visit todo1 h (List.append_nil _).symm trivial
    | Bound _ | «Sort» _ =>
      subst n
      unwind h
      exact visit todo1 h (List.append_nil _).symm trivial
  · have hb0 : b = false := by simpa using hb
    have hin := hbf hb0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
    unwind h
    refine finish _ _ h (fun x hx => ?_) (fun _ hx => hx) hsub1 (.inl he1)
    obtain ⟨n, hn, hc, hch⟩ := hold seen1 [] hsub1 (.inl he1) x
      ((hmem x).mp hx |>.elim (fun h => h ▸ hin) id)
    exact ⟨n, hn, hc, fun c hc' => by simpa using hch c hc'⟩

open Classical in
/-- The local index the closure of `independent` reads off a field handle. -/
noncomputable def fieldIndex (t : term.Terms) (x : U32) : U32 :=
  if h : ∃ i, termCell t.scope x.val = some (.Free i) then Classical.choose h else 0#u32

private theorem fieldIndex_of {t : term.Terms} {x i : U32}
    (h : termCell t.scope x.val = some (.Free i)) : fieldIndex t x = i := by
  have hex : ∃ j, termCell t.scope x.val = some (.Free j) := ⟨i, h⟩
  unfold fieldIndex
  rw [dite_eq_left hex]
  exact expr_ast.Node.Free.inj (Option.some.inj ((Classical.choose_spec hex).symm.trans h))

open Classical in
private noncomputable def viewFreeIndex (c : term.Terms) (x : U32) : U32 :=
  if h : ∃ i, scope_backend.Storage.view_node c.scope x = ok (.Free i) then Classical.choose h else 0#u32

private theorem viewFreeIndex_of {c : term.Terms} {x i : U32}
    (h : scope_backend.Storage.view_node c.scope x = ok (.Free i)) : viewFreeIndex c x = i := by
  have hex : ∃ j, scope_backend.Storage.view_node c.scope x = ok (.Free j) := ⟨i, h⟩
  unfold viewFreeIndex
  rw [dite_eq_left hex]
  exact scope_backend.NodeView.Free.inj (Result.ok_injective ((Classical.choose_spec hex).symm.trans h))

private theorem view_node_of_free_cell {s : scope_backend.Storage} {x i : U32}
    (hpwf : ArenaWF s.packed) (h : termCell s x.val = some (.Free i)) :
    scope_backend.Storage.view_node s x = ok (.Free i) := by
  rw [termCell_eq] at h
  cases hp : arenaCell s.packed x.val with
  | none => simp [hp] at h
  | some p =>
    rw [hp, Option.bind_some] at h
    cases hk : p.kind <;> simp only [packedTerm, hk] at h
    case Free =>
      cases expr_ast.Node.Free.inj (Option.some.inj h)
      unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
        scope_backend.PackedNode.decode_view
      simp only [lift, bind_ok]
      rw [hpwf.packed_uncached_of_arenaCell (by rwa [cast_usize_val]), bind_ok, hk]
    all_goals simp [Option.bind_eq_some_iff] at h

/-- `inductive::independent` (`inductive.rs:427-463`): an accepted check certifies that the decoded
term mentions none of the free locals the field handles are. -/
theorem independent_sound {L : verified_arena.Arena level_ast.Univ} {t : term.Terms} {e : U32}
    {fields : Slice U32} {raw : RawTerm} (hok : TermStoreOK L t.scope)
    (hr : RawTermDenotes (termCell t.scope) e raw)
    (h : inductive.independent t e fields = Result.ok (.Ok ())) :
    ∀ x ∈ fields.val, ∀ i, termCell t.scope x.val = some (.Free i) → ¬ FreeIn i raw := by
  unfold inductive.independent at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at h
  obtain ⟨indices, hind, h⟩ := bind_eq_ok h
  have hiv : indices.val = fields.val.map (viewFreeIndex t) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hind
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hind
    obtain ⟨l, hl, hind⟩ := bind_eq_ok hind
    have hl' := iterToList_spec (map_pops
      (f := inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32) slice_pops
      (g := viewFreeIndex) (fun c x y c' hc => by
        simp only [inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32.call_mut,
          term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hc
        obtain ⟨n, hn, hc⟩ := bind_eq_ok hc
        cases n with
        | Free i1 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
          exact ⟨(viewFreeIndex_of hn).symm, rfl⟩
        | _ => simp at hc)) _ _ _ hl
    split at hind
    · cases Result.ok_injective hind
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at hind
  intro x hx i hcell
  have hidx : i ∈ indices.val := by
    rw [hiv]
    exact List.mem_map.mpr ⟨x, hx, viewFreeIndex_of (view_node_of_free_cell hok.store.packed hcell)⟩
  obtain ⟨o, hmin, h⟩ := bind_eq_ok h
  unfold core.iter.traits.iterator.Iterator.min.default at hmin
  obtain ⟨⟨item, it1⟩, hn, hmin⟩ := bind_eq_ok hmin
  obtain ⟨ho, hrest⟩ := slice_pops _ _ _ hn
  have hR : sliceRest ({ slice := alloc.vec.Vec.deref indices, i := 0 } : core.slice.iter.Iter U32) =
      indices.val := by simp [sliceRest, alloc.vec.Vec.deref]
  rw [hR] at ho hrest
  simp only [Aeneas.Std.uncurry_apply_pair] at hmin
  cases item with
  | none =>
    cases hi : indices.val with
    | nil => rw [hi] at hidx; cases hidx
    | cons y ys => rw [hi] at ho; cases ho
  | some f0 =>
    dsimp only at hmin
    obtain ⟨first, hml, hmin⟩ := bind_eq_ok hmin
    cases Result.ok_injective hmin
    have hmin' : ∀ y ∈ indices.val, first.val ≤ y.val := by
      obtain ⟨h1, h2⟩ := minLoop_le slice_pops _ _ _ hml
      intro y hy
      cases hi : indices.val with
      | nil => rw [hi] at hy; cases hy
      | cons z zs =>
        rw [hi] at ho hrest hy
        simp only [List.head?_cons, Option.some.injEq] at ho
        subst ho
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h1
        · exact h2 y (by rw [hrest]; exact hy)
    simp only [lift, bind_ok] at h
    obtain ⟨seen, hs, h⟩ := bind_eq_ok h
    have hnone : ∀ k, ¬ SetMem seen k := by
      simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
        std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
      unwind hs
      cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty]
    obtain ⟨s1, hloop, h⟩ := bind_eq_ok h
    cases s1 with
    | inr e1 => simp at h
    | inl u =>
    obtain ⟨F, -, hF2, hF3⟩ := independent_loop_ok _ _ _ _ _ _ _ hloop rfl hok
      (fun x hx => absurd hx (hnone x))
    exact indepClosed_no_free hok hF3 hmin' hr (hF2 e (List.mem_singleton_self e)) i hidx

end Layered.Check

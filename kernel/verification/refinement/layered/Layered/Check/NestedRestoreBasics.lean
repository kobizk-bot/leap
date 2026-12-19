import Layered.Check.CheckBlockBasics

/-!
# Term-Scope Growth and Slice Lookups Around the Nested Pass

A step that replaces only the term scope, the parameter scope of the nested pass, and lookups in slices of
names.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Growing only the term scope -/

/-- `t'` replaces only the term scope of `t`, extends its nodes and keeps the store invariant. -/
def ScopeGrow (t t' : term.Terms) : Prop :=
  StoreOK t'.u.levels t'.scope ∧ TermArenasExtend t.scope t'.scope ∧ ScopeOnly t t'

theorem ScopeGrow.refl {t : term.Terms} (hok : StoreOK t.u.levels t.scope) : ScopeGrow t t := by
  exact ⟨hok, TermArenasExtend.refl _, ScopeOnly.refl _⟩

theorem ScopeGrow.trans {a b c : term.Terms} (h1 : ScopeGrow a b) (h2 : ScopeGrow b c) : ScopeGrow a c :=
  ⟨h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem ScopeGrow.termsGrow {t t' : term.Terms} (h : ScopeGrow t t') : TermsGrow t t' := by
  intro _ hlw hinst
  obtain ⟨hok', hx, hs⟩ := h
  have hu : t'.u = t.u := by rw [hs]
  refine ⟨hok', hu ▸ hlw, hinst.scope_grow hs hx, hx, by rw [hu]; exact ArenaExtends.refl _⟩

/-- `inp'` replaces only the terms of `inp`, and the terms grow in scope only. -/
def RestoreStep (inp inp' : parse.Input) : Prop :=
  inp' = { inp with t := inp'.t } ∧ ScopeGrow inp.t inp'.t

theorem RestoreStep.refl {inp : parse.Input} (hok : StoreOK inp.t.u.levels inp.t.scope) : RestoreStep inp inp :=
  ⟨rfl, ScopeGrow.refl hok⟩

theorem RestoreStep.trans {a b c : parse.Input} (h1 : RestoreStep a b) (h2 : RestoreStep b c) : RestoreStep a c := by
  obtain ⟨e1, g1⟩ := h1
  obtain ⟨e2, g2⟩ := h2
  refine ⟨?_, g1.trans g2⟩
  calc c = _ := e2
    _ = _ := by rw [e1]

theorem RestoreStep.terms {inp : parse.Input} {t : term.Terms} (h : ScopeGrow inp.t t) :
    RestoreStep inp { inp with t := t } :=
  ⟨rfl, h⟩

theorem RestoreStep.grow {inp inp' : parse.Input} (h : RestoreStep inp inp') : ScopeGrow inp.t inp'.t :=
  h.2

/-! ### The nested pass's parameters -/

/-- The allowed locals of a restored term: the nested pass's parameters. -/
def paramsF (pqs : List (U32 × RawTerm)) : Nat → Prop := addQs (fun _ => False) pqs

/-- The nested pass's parameters `pqs` over the nodes `nodes`: they are opened locals of its saved locals,
each parameter's type mentions only earlier parameters, and each container application it rewrites to
mentions only parameters. -/
def NestedRestoreAt (nodes : scope_backend.Storage) (nst : inductive.Nested)
    (pqs : List (U32 × RawTerm)) : Prop :=
  nst.params.val.length < 2 ^ 32 ∧ OpenedRun nodes nst.locals nst.params.val pqs ∧
    TeleScoped (fun _ => False) pqs ∧ ∀ p ∈ nst.mapping.val, RawScoped nodes p.2 (paramsF pqs)

theorem NestedRestoreAt.mono {a b : scope_backend.Storage} {nst : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (h : NestedRestoreAt a nst pqs) (hx : TermArenasExtend a b) :
    NestedRestoreAt b nst pqs :=
  ⟨h.1, h.2.1.grow hx ⟨[], by simp⟩, h.2.2.1, fun p hp => (h.2.2.2 p hp).mono hx fun _ h => h⟩

/-! ### Literal-gated variants for `Nested` -/

/-- No raw term has a literal under the disabled gate `⟨false, false⟩`. -/
theorem rawHasLit_off : ∀ {r : RawTerm}, ¬ RawHasLit ⟨false, false⟩ r
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => by simp [RawHasLit]
  | .app f a | .lam f a | .pi f a => by simp [RawHasLit, rawHasLit_off (r := f), rawHasLit_off (r := a)]
  | .letE t v b => by simp [RawHasLit, rawHasLit_off (r := t), rawHasLit_off (r := v), rawHasLit_off (r := b)]
  | .proj _ _ s => rawHasLit_off (r := s)

/-- Shifting de Bruijn indices does not introduce gated literals. -/
private theorem rawHasLit_shift {g : LitGate} : ∀ {t : RawTerm} {k a : Nat}, RawHasLit g (t.shift k a) → RawHasLit g t
  | .bound _, _, _, h => by simp [RawTerm.shift, RawHasLit] at h
  | .free _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .natLit _, _, _, h | .strLit _, _, _, h => h
  | .app f a, _, _, h | .lam f a, _, _, h | .pi f a, _, _, h => by
    simp only [RawTerm.shift, RawHasLit] at h ⊢
    exact h.imp rawHasLit_shift rawHasLit_shift
  | .letE t v b, _, _, h => by
    simp only [RawTerm.shift, RawHasLit] at h ⊢
    exact h.imp rawHasLit_shift (Or.imp rawHasLit_shift rawHasLit_shift)
  | .proj _ _ s, _, _, h => rawHasLit_shift (t := s) h

/-- Block substitution introduces gated literals only from the body or the substituted arguments. -/
theorem rawHasLit_substBlock {g : LitGate} {args : List RawTerm} :
    ∀ {t : RawTerm} {d : Nat}, RawHasLit g (t.substBlock args d) → RawHasLit g t ∨ ∃ a ∈ args, RawHasLit g a
  | .bound k, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawHasLit] at h
    · split at h
      · exact .inr ⟨_, List.getElem_mem _, rawHasLit_shift h⟩
      · simp [RawHasLit] at h
  | .free _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => .inl h
  | .app f a, _, h | .lam f a, _, h | .pi f a, _, h => by
    simp only [RawTerm.substBlock, RawHasLit] at h ⊢
    rcases h with h | h
    · exact (rawHasLit_substBlock h).imp .inl id
    · exact (rawHasLit_substBlock h).imp .inr id
  | .letE t v b, _, h => by
    simp only [RawTerm.substBlock, RawHasLit] at h ⊢
    rcases h with h | h | h
    · exact (rawHasLit_substBlock h).imp .inl id
    · exact (rawHasLit_substBlock h).imp (fun h => .inr (.inl h)) id
    · exact (rawHasLit_substBlock h).imp (fun h => .inr (.inr h)) id
  | .proj _ _ s, _, h => rawHasLit_substBlock (t := s) h

/-- Closing a free variable does not introduce gated literals. -/
private theorem rawHasLit_close {g : LitGate} {fv : U32} :
    ∀ {r : RawTerm} {d : Nat}, RawHasLit g (r.close fv d) → RawHasLit g r
  | .bound _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .free u, _, h => by simp only [RawTerm.close] at h; split at h <;> simp [RawHasLit] at h
  | .app f a, _, h | .lam f a, _, h | .pi f a, _, h => by
    simp only [RawTerm.close, RawHasLit] at h ⊢; exact h.imp rawHasLit_close rawHasLit_close
  | .letE t v b, _, h => by
    simp only [RawTerm.close, RawHasLit] at h ⊢; exact h.imp rawHasLit_close (Or.imp rawHasLit_close rawHasLit_close)
  | .proj _ _ s, _, h => rawHasLit_close (r := s) h

/-- Binding a parameter telescope over a body introduces gated literals only from the domains or body. -/
theorem rawHasLit_bindRaw {g : LitGate} {lambda : Bool} :
    ∀ {qs : List (U32 × RawTerm)} {body : RawTerm},
      RawHasLit g (bindRaw lambda qs body) → (∃ q ∈ qs, RawHasLit g q.2) ∨ RawHasLit g body
  | [], _, h => .inr h
  | q :: qs, body, h => by
    have hstep : RawHasLit g q.2 ∨ RawHasLit g ((bindRaw lambda qs body).close q.1 0) := by
      cases lambda <;> exact h
    rcases hstep with hq | hb
    · exact .inl ⟨q, List.mem_cons_self, hq⟩
    · rcases rawHasLit_bindRaw (rawHasLit_close hb) with ⟨q', hq', hl⟩ | hl
      · exact .inl ⟨q', List.mem_cons_of_mem _ hq', hl⟩
      · exact .inr hl

/-- Left-folded applications hold a gated literal only if the head or an argument does. -/
theorem rawHasLit_foldl_app {g : LitGate} {hd : RawTerm} {args : List RawTerm}
    (h : RawHasLit g (args.foldl RawTerm.app hd)) : RawHasLit g hd ∨ ∃ a ∈ args, RawHasLit g a := by
  induction args generalizing hd with
  | nil => exact .inl h
  | cons a args ih =>
    rcases ih h with (hh | ha) | ⟨b, hb, hlb⟩
    · exact .inl hh
    · exact .inr ⟨a, List.mem_cons_self, ha⟩
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hlb⟩

/-- A spine argument's gated literal occurs in the spine's term. -/
theorem rawHasLit_spine_arg {g : LitGate} : ∀ {r x : RawTerm}, x ∈ (RawTerm.spine r).2 → RawHasLit g x → RawHasLit g r
  | .app f a, x, hx, h => by
    simp only [RawTerm.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact .inl (rawHasLit_spine_arg hx h)
    · exact .inr h
  | .bound _, _, hx, _ | .free _, _, hx, _ | .sort _, _, hx, _ | .const _ _, _, hx, _
  | .lam _ _, _, hx, _ | .pi _ _, _, hx, _ | .letE _ _ _, _, hx, _ | .natLit _, _, hx, _
  | .strLit _, _, hx, _ | .proj _ _ _, _, hx, _ => by simp [RawTerm.spine] at hx

/-- A term in the arena whose decoded raw term has all free variables in `F` and holds no literals gated by `gL`. -/
def RawScopedLit (nodes : scope_backend.Storage) (gL : LitGate) (e : U32) (F : Nat → Prop) : Prop :=
  ∃ raw, RawTermDenotes (termCell nodes) e raw ∧ (∀ i, FreeIn i raw → F i.val) ∧ ¬ RawHasLit gL raw

/-- Drop the literal-freedom conjunct of `RawScopedLit`. -/
theorem RawScopedLit.toScoped {nodes : scope_backend.Storage} {gL : LitGate} {e : U32} {F : Nat → Prop}
    (h : RawScopedLit nodes gL e F) : RawScoped nodes e F :=
  let ⟨raw, hr, hf, _⟩ := h; ⟨raw, hr, hf⟩

/-- Under the disabled literal gate, `RawScoped` implies `RawScopedLit`. -/
theorem RawScopedLit.of_off {nodes : scope_backend.Storage} {e : U32} {F : Nat → Prop}
    (h : RawScoped nodes e F) : RawScopedLit nodes ⟨false, false⟩ e F :=
  let ⟨raw, hr, hf⟩ := h; ⟨raw, hr, hf, rawHasLit_off⟩

/-- Combine `RawScoped` with a literal-freedom proof into `RawScopedLit`. -/
theorem RawScopedLit.of_scoped_noLit {nodes : scope_backend.Storage} {gL : LitGate} {e : U32} {F : Nat → Prop}
    (h : RawScoped nodes e F) (hnl : ∀ raw, RawTermDenotes (termCell nodes) e raw → ¬ RawHasLit gL raw) :
    RawScopedLit nodes gL e F :=
  let ⟨raw, hr, hf⟩ := h; ⟨raw, hr, hf, hnl raw hr⟩

/-- `RawScopedLit` is monotone in arena extension and the free-variable predicate. -/
theorem RawScopedLit.mono {a b : scope_backend.Storage} {gL : LitGate} {e : U32} {F F' : Nat → Prop}
    (h : RawScopedLit a gL e F) (hx : TermArenasExtend a b) (hF : ∀ i, F i → F' i) :
    RawScopedLit b gL e F' :=
  let ⟨raw, hr, hf, hnl⟩ := h; ⟨raw, hr.mono hx.cells, fun i hi => hF _ (hf i hi), hnl⟩

/-- `NestedRestoreAt` extended with `gL`-literal freedom on parameter domains and container mappings. -/
def NestedRestoreAtLit (nodes : scope_backend.Storage) (gL : LitGate) (nst : inductive.Nested)
    (pqs : List (U32 × RawTerm)) : Prop :=
  nst.params.val.length < 2 ^ 32 ∧ OpenedRun nodes nst.locals nst.params.val pqs ∧
    TeleScoped (fun _ => False) pqs ∧
    (∀ q ∈ pqs, ¬ RawHasLit gL q.2) ∧
    ∀ p ∈ nst.mapping.val, RawScopedLit nodes gL p.2 (paramsF pqs)

/-- `NestedRestoreAtLit` is monotone in term-arena extension. -/
theorem NestedRestoreAtLit.mono {a b : scope_backend.Storage} {gL : LitGate} {nst : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (h : NestedRestoreAtLit a gL nst pqs) (hx : TermArenasExtend a b) :
    NestedRestoreAtLit b gL nst pqs :=
  ⟨h.1, h.2.1.grow hx ⟨[], by simp⟩, h.2.2.1, h.2.2.2.1, fun p hp => (h.2.2.2.2 p hp).mono hx fun _ h => h⟩

/-- Drop the literal-freedom conjuncts of `NestedRestoreAtLit`. -/
theorem NestedRestoreAtLit.toAt {nodes : scope_backend.Storage} {gL : LitGate} {nst : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (h : NestedRestoreAtLit nodes gL nst pqs) :
    NestedRestoreAt nodes nst pqs :=
  ⟨h.1, h.2.1, h.2.2.1, fun p hp => (h.2.2.2.2 p hp).toScoped⟩

/-- Upgrade `NestedRestoreAt` to `NestedRestoreAtLit` under the disabled literal gate. -/
theorem NestedRestoreAt.toLitOff {nodes : scope_backend.Storage} {nst : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (h : NestedRestoreAt nodes nst pqs) :
    NestedRestoreAtLit nodes ⟨false, false⟩ nst pqs :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ => rawHasLit_off, fun p hp => RawScopedLit.of_off (h.2.2.2 p hp)⟩

/-- Existential witness version of `NestedRestoreAtLit`. -/
def NestedRestoreOKLit (t : term.Terms) (gL : LitGate) (nst : inductive.Nested) : Prop :=
  ∃ pqs, NestedRestoreAtLit t.scope gL nst pqs

/-- `NestedRestoreOKLit` is monotone in term-arena extension. -/
theorem NestedRestoreOKLit.mono {t t' : term.Terms} {gL : LitGate} {nst : inductive.Nested}
    (h : NestedRestoreOKLit t gL nst) (hx : TermArenasExtend t.scope t'.scope) :
    NestedRestoreOKLit t' gL nst :=
  let ⟨pqs, hn⟩ := h; ⟨pqs, hn.mono hx⟩

/-- Every term of a declaration (its type and, for a recursor, every computation rule RHS) holds no `gL`-gated literal. -/
def RowNoLit (nodes : scope_backend.Storage) (gL : LitGate) (d : env.Decl) : Prop :=
  (∀ r, RawTermDenotes (termCell nodes) d.ty r → ¬ RawHasLit gL r) ∧
  ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
    ∀ rl ∈ rules.val, ∀ r, RawTermDenotes (termCell nodes) rl.rhs r → ¬ RawHasLit gL r

/-- Every row satisfies `RowNoLit` under the disabled literal gate. -/
theorem RowNoLit.of_off {nodes : scope_backend.Storage} {d : env.Decl} : RowNoLit nodes ⟨false, false⟩ d :=
  ⟨fun _ _ => rawHasLit_off, fun _ _ _ _ _ _ _ _ _ _ _ _ => rawHasLit_off⟩

/-! ### Helpers -/

theorem slice_find_mem {T P : Type} {inst : core.ops.function.FnMut P T Bool} {p : P} :
    ∀ {it it' : core.slice.iter.Iter T} {x : T},
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find inst it p = Result.ok (some x, it') →
      x ∈ sliceRest it := by
  intro it it' x h
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find at h
  revert h
  suffices ∀ (it it' : core.slice.iter.Iter T) (p : P) (o : Option T),
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter T) inst it p = Result.ok (o, it') →
      ∀ x, o = some x → x ∈ sliceRest it from fun h => this _ _ _ _ h x rfl
  intro it it' p o h
  revert h
  revert it it' p o
  partial_induct StdModel.find
  intro loop ih it it' p o h x hx
  dsimp only at h
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases item with
  | none => cases Result.ok_injective h; cases hx
  | some y =>
    obtain ⟨⟨keep, p1⟩, -, h⟩ := bind_eq_ok h
    have hy : y ∈ sliceRest it := List.mem_of_mem_head? ho.symm
    cases keep
    · have := ih _ _ _ _ h x hx
      rw [hrest] at this
      exact List.mem_of_mem_tail this
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hx
      exact hy

theorem forall₂_choose {α β : Type} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, R x y ∧ Q y) → ∃ ys, List.Forall₂ R l ys ∧ ∀ y ∈ ys, Q y
  | [], _ => ⟨[], .nil, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, hy, hq⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hqs⟩ := forall₂_choose (l := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, .cons hy hys, by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact hqs z hz⟩

theorem slice_index_from_mem {s sl : Slice U32} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s { start := a } = Result.ok sl) :
    ∀ x ∈ sl.val, x ∈ s.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeFromUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    intro x hx
    simp [Slice.drop, Slice.from_val] at hx
    exact List.mem_of_mem_drop hx
  · simp at h

theorem slice_index_to_mem {s sl : Slice U32} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s { «end» := a } = Result.ok sl) :
    ∀ x ∈ sl.val, x ∈ s.val := by
  unfold core.slice.index.Slice.index at h
  dsimp only [core.slice.index.SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · cases Result.ok_injective h
    intro x hx
    have hx' : x ∈ s.val.slice 0 a.val := by simpa [Slice.from_val] using hx
    simp only [List.slice, List.drop_zero] at hx'
    exact List.mem_of_mem_take hx'
  · simp at h

theorem checker_new_terms {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {s : nbe.Store}
    {ps : alloc.vec.Vec U32} {ck : check.Checker} (h : check.Checker.new cfg t ev ctx s ps = Result.ok ck) : ck.en.t = t := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, _, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (engine_new_fields hen).1

end Layered.Check

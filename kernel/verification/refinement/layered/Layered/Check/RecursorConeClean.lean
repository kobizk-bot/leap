import Layered.Check.QuoteRel
import SessionTheory.ListLemmas
import Layered.Check.RecursorDeclarations
import Layered.Check.NameScoping
import Layered.Check.BlockDecls
import Layered.Check.GenerateInner
import Layered.Check.InferHeads

/-!
# Cone Closure of Generated Recursors (`inductive.rs`: `recursor_declarations`)

Proves that every leaf (constant, projection owner, nat literal, or string literal) occurring in
a generated recursor's type or computation rule right-hand side satisfies `AllowedLeaf (engineWorld ck.en)
K AllowNat AllowStr`, assuming `ConeWorld (engineWorld ck.en) K AllowNat AllowStr`, `Δ.unsafe_ = false`,
and leaf closure of the block's former and constructor types, names, and safe non-partial definition rows
unfolded during positivity checking (`ExposeStep`). The constant-only specialization
`recursor_declarations_cone` instantiates `ConeWorld (engineWorld ck.en) K True True`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A leaf of a raw term tracked by cone and literal closure: a constant/projection owner,
a natural literal, or a string literal. -/
inductive ConeLeaf where
  | const (c : U32)
  | nat
  | str

/-- The leaf `x` occurs in a raw term (as a constant, projection owner, `.natLit`, or `.strLit`). -/
def LeafIn (x : ConeLeaf) : RawTerm → Prop
  | .const n _ => x = .const n
  | .proj n _ s => x = .const n ∨ LeafIn x s
  | .app f a | .lam f a | .pi f a => LeafIn x f ∨ LeafIn x a
  | .letE t v b => LeafIn x t ∨ LeafIn x v ∨ LeafIn x b
  | .natLit _ => x = .nat
  | .strLit _ => x = .str
  | _ => False

/-- Two-colored leaf allowance: constants/projection owners satisfy `SafeAllowed W K`,
`.natLit` requires `AllowNat`, and `.strLit` requires `AllowStr`. -/
def AllowedLeaf (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) : ConeLeaf → Prop
  | .const c => SafeAllowed W K c
  | .nat => AllowNat
  | .str => AllowStr

/-- Two-colored leaf allowance for evaluation inputs: constants/projection owners satisfy
`EvalAllowed W K AllowNat`, `.natLit` requires `AllowNat`, and `.strLit` requires `AllowStr`. -/
def EvalLeaf (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) : ConeLeaf → Prop
  | .const c => EvalAllowed W K AllowNat c
  | .nat => AllowNat
  | .str => AllowStr

theorem EvalLeaf.toAllowed {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {x : ConeLeaf}
    (h : EvalLeaf W K AllowNat AllowStr x) : AllowedLeaf W K AllowNat AllowStr x := by
  cases x with
  | const _ => exact h.1
  | nat | str => exact h

/-- `LeafIn (.const c) r` coincides with `ConstIn c r`. -/
private theorem leafIn_const_iff {c : U32} : ∀ {r : RawTerm}, LeafIn (.const c) r ↔ ConstIn c r
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => by simp [LeafIn, ConstIn]
  | .const n _ => by simp [LeafIn, ConstIn, eq_comm]
  | .proj n _ s => by simp [LeafIn, ConstIn, eq_comm, leafIn_const_iff (r := s)]
  | .app f a | .lam f a | .pi f a => by simp [LeafIn, ConstIn, leafIn_const_iff (r := f), leafIn_const_iff (r := a)]
  | .letE t v b => by simp [LeafIn, ConstIn, leafIn_const_iff (r := t), leafIn_const_iff (r := v), leafIn_const_iff (r := b)]

/-- `RawHasLit g r` coincides with `LeafIn .nat r` / `LeafIn .str r` for the gated kinds of `g`. -/
private theorem rawHasLit_iff_leafIn {g : LitGate} :
    ∀ {r : RawTerm}, RawHasLit g r ↔ (g.nat = true ∧ LeafIn .nat r) ∨ (g.str = true ∧ LeafIn .str r)
  | .bound _ | .free _ | .sort _ | .const _ _ => by simp [RawHasLit, LeafIn]
  | .natLit _ => by simp [RawHasLit, LeafIn]
  | .strLit _ => by simp [RawHasLit, LeafIn]
  | .proj _ _ s => by simp [RawHasLit, LeafIn, rawHasLit_iff_leafIn (r := s)]
  | .app f a | .lam f a | .pi f a => by
    simp only [RawHasLit, LeafIn, rawHasLit_iff_leafIn (r := f), rawHasLit_iff_leafIn (r := a)]
    tauto
  | .letE t v b => by
    simp only [RawHasLit, LeafIn, rawHasLit_iff_leafIn (r := t), rawHasLit_iff_leafIn (r := v),
      rawHasLit_iff_leafIn (r := b)]
    tauto

/-- A gated literal in a decoded raw term gives `TermHasLit` on the underlying node DAG. -/
private theorem rawHasLit_to_termHasLit {nodes : Nat → Option expr_ast.Node} {g : LitGate}
    {e : U32} {raw : RawTerm} (h : RawTermDenotes nodes e raw) :
    RawHasLit g raw → TermHasLit (fun u => nodes u.val) g e := by
  induction h with
  | bound _ | free _ | sort _ | const _ => intro hl; cases hl
  | natLit hc => intro hl; exact .nat hl hc
  | strLit hc => intro hl; exact .str hl hc
  | app hc _ _ ih1 ih2 => rintro (hl | hl); exact .appL hc (ih1 hl); exact .appR hc (ih2 hl)
  | lam hc _ _ ih1 ih2 => rintro (hl | hl); exact .lamDom hc (ih1 hl); exact .lamBody hc (ih2 hl)
  | pi hc _ _ ih1 ih2 => rintro (hl | hl); exact .piDom hc (ih1 hl); exact .piBody hc (ih2 hl)
  | letE hc _ _ _ ih1 ih2 ih3 =>
    rintro (hl | hl | hl)
    · exact .letTy hc (ih1 hl)
    · exact .letVal hc (ih2 hl)
    · exact .letBody hc (ih3 hl)
  | proj hc _ ih => intro hl; exact .projRecv hc (ih hl)

/-- `TermHasLit _ ⟨false, true⟩` coincides with `CTermHasStr`. -/
private theorem termHasLit_str_iff_cTermHasStr {node : U32 → Option expr_ast.Node} {e : U32} :
    TermHasLit node ⟨false, true⟩ e ↔ CTermHasStr node e := by
  refine ⟨fun ht => ?_, fun hs => ?_⟩
  · induction ht with
    | nat h _ => cases h
    | str _ hc => exact .str hc
    | appL hc _ ih => exact .appL hc ih
    | appR hc _ ih => exact .appR hc ih
    | lamDom hc _ ih => exact .lamDom hc ih
    | lamBody hc _ ih => exact .lamBody hc ih
    | piDom hc _ ih => exact .piDom hc ih
    | piBody hc _ ih => exact .piBody hc ih
    | letTy hc _ ih => exact .letTy hc ih
    | letVal hc _ ih => exact .letVal hc ih
    | letBody hc _ ih => exact .letBody hc ih
    | projRecv hc _ ih => exact .projRecv hc ih
  · induction hs with
    | str hc => exact .str rfl hc
    | appL hc _ ih => exact .appL hc ih
    | appR hc _ ih => exact .appR hc ih
    | lamDom hc _ ih => exact .lamDom hc ih
    | lamBody hc _ ih => exact .lamBody hc ih
    | piDom hc _ ih => exact .piDom hc ih
    | piBody hc _ ih => exact .piBody hc ih
    | letTy hc _ ih => exact .letTy hc ih
    | letVal hc _ ih => exact .letVal hc ih
    | letBody hc _ ih => exact .letBody hc ih
    | projRecv hc _ ih => exact .projRecv hc ih

/-- `.nat` leaf occurrence in a decoded raw term coincides with `TermHasLit _ ⟨true, false⟩`. -/
private theorem termHasLit_nat_iff_leafIn {node : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}
    (hn : ∀ u : U32, node u = nodes u.val) {e : U32} {raw : RawTerm}
    (h : RawTermDenotes nodes e raw) : TermHasLit node ⟨true, false⟩ e ↔ LeafIn .nat raw := by
  have heq : node = fun u => nodes u.val := funext hn
  subst heq
  simpa [rawHasLit_iff_leafIn] using (⟨Layered.Nbe.RawTermDenotes.hasLit h, rawHasLit_to_termHasLit h⟩ :
    TermHasLit (fun u => nodes u.val) ⟨true, false⟩ e ↔ RawHasLit ⟨true, false⟩ raw)

/-- `.str` leaf occurrence in a decoded raw term coincides with `CTermHasStr`. -/
theorem cTermHasStr_iff_leafIn {node : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}
    (hn : ∀ u : U32, node u = nodes u.val) {e : U32} {raw : RawTerm}
    (h : RawTermDenotes nodes e raw) : CTermHasStr node e ↔ LeafIn .str raw := by
  have heq : node = fun u => nodes u.val := funext hn
  subst heq
  rw [← termHasLit_str_iff_cTermHasStr]
  simpa [rawHasLit_iff_leafIn] using (⟨Layered.Nbe.RawTermDenotes.hasLit h, rawHasLit_to_termHasLit h⟩ :
    TermHasLit (fun u => nodes u.val) ⟨false, true⟩ e ↔ RawHasLit ⟨false, true⟩ raw)

private theorem leafIn_shift {x : ConeLeaf} : ∀ {t : RawTerm} {k a : Nat}, LeafIn x (t.shift k a) → LeafIn x t
  | .bound _, _, _, h => by simp [RawTerm.shift, LeafIn] at h
  | .free _, _, _, h => h
  | .app _ _, _, _, h | .lam _ _, _, _, h | .pi _ _, _, _, h => by
    simp only [RawTerm.shift, LeafIn] at h ⊢
    exact h.imp leafIn_shift leafIn_shift
  | .letE _ _ _, _, _, h => by
    simp only [RawTerm.shift, LeafIn] at h ⊢
    exact h.imp leafIn_shift (Or.imp leafIn_shift leafIn_shift)
  | .proj _ _ _, _, _, h => by simp only [RawTerm.shift, LeafIn] at h ⊢; exact h.imp id leafIn_shift
  | .sort _, _, _, h | .const _ _, _, _, h | .natLit _, _, _, h | .strLit _, _, _, h => by
    simp only [RawTerm.shift] at h; exact h

private theorem leafIn_substBlock {x : ConeLeaf} {args : List RawTerm} :
    ∀ {t : RawTerm} {d : Nat}, LeafIn x (t.substBlock args d) → LeafIn x t ∨ ∃ a ∈ args, LeafIn x a
  | .bound k, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [LeafIn] at h
    · split at h
      · exact .inr ⟨_, List.getElem_mem _, leafIn_shift h⟩
      · simp [LeafIn] at h
  | .free _, _, h => .inl h
  | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => by
    simp only [RawTerm.substBlock, LeafIn] at h ⊢
    rcases h with h | h
    · exact (leafIn_substBlock h).imp .inl id
    · exact (leafIn_substBlock h).imp .inr id
  | .letE _ _ _, _, h => by
    simp only [RawTerm.substBlock, LeafIn] at h ⊢
    rcases h with h | h | h
    · exact (leafIn_substBlock h).imp .inl id
    · exact (leafIn_substBlock h).imp (fun h => .inr (.inl h)) id
    · exact (leafIn_substBlock h).imp (fun h => .inr (.inr h)) id
  | .proj _ _ _, _, h => by
    simp only [RawTerm.substBlock, LeafIn] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (leafIn_substBlock h).imp .inr id
  | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => by
    simp only [RawTerm.substBlock] at h; exact .inl h

/-! ### Pure `LeafIn` syntax lemmas -/

/-- An unannotated term mentions only leaves already present before stripping annotations. -/
private theorem leafIn_unannotates {un bin : List (Option U32)} {r r' : RawTerm}
    (h : Unannotates un bin r r') {c : ConeLeaf} (hc : LeafIn c r') : LeafIn c r := by
  induction h with
  | done _ _ => exact hc
  | unary _ _ ih => exact .inr (ih hc)
  | binary _ _ ih => exact .inl (.inr (ih hc))

private theorem leafIn_close : ∀ {r : RawTerm} {x : U32} {d : Nat} {c : ConeLeaf},
    LeafIn c (r.close x d) ↔ LeafIn c r
  | .bound _, _, _, _ => Iff.rfl
  | .free v, x, d, c => by
    unfold RawTerm.close
    split <;> simp [LeafIn]
  | .sort _, _, _, _ => Iff.rfl
  | .const _ _, _, _, _ => Iff.rfl
  | .app f a, x, d, c => by
    simp only [RawTerm.close, LeafIn, leafIn_close (r := f), leafIn_close (r := a)]
  | .lam t b, x, d, c => by
    simp only [RawTerm.close, LeafIn, leafIn_close (r := t), leafIn_close (r := b)]
  | .pi t b, x, d, c => by
    simp only [RawTerm.close, LeafIn, leafIn_close (r := t), leafIn_close (r := b)]
  | .letE t v b, x, d, c => by
    simp only [RawTerm.close, LeafIn, leafIn_close (r := t), leafIn_close (r := v),
      leafIn_close (r := b)]
  | .proj _ _ s, x, d, c => by
    simp only [RawTerm.close, LeafIn, leafIn_close (r := s)]
  | .natLit _, _, _, _ => Iff.rfl
  | .strLit _, _, _, _ => Iff.rfl

/-- Level mapping preserves the constants occurring in a raw term. -/
private theorem leafIn_rawLvlMap {R : U32 → U32 → Prop} {r r' : RawTerm}
    (h : RawLvlMap R r r') {c : ConeLeaf} (hc : LeafIn c r') : LeafIn c r := by
  induction h with
  | const _ => exact hc
  | app _ _ ihf iha => exact hc.imp ihf iha
  | lam _ _ iht ihb => exact hc.imp iht ihb
  | pi _ _ iht ihb => exact hc.imp iht ihb
  | letE _ _ _ iht ihv ihb =>
    rcases hc with hc | hc | hc
    · exact .inl (iht hc)
    · exact .inr (.inl (ihv hc))
    · exact .inr (.inr (ihb hc))
  | proj _ ihs => exact hc.imp id ihs
  | _ => exact hc

/-- Constants of a left-folded application spine are those of the head or of an argument. -/
private theorem leafIn_foldl_app {f : RawTerm} {args : List RawTerm} {c : ConeLeaf} :
    LeafIn c (args.foldl .app f) ↔ LeafIn c f ∨ ∃ a ∈ args, LeafIn c a := by
  induction args generalizing f with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, LeafIn, List.mem_cons, exists_eq_or_imp]
    tauto

/-- Constants of the spine head or arguments are constants of the original raw term. -/
private theorem leafIn_spine : ∀ {r : RawTerm} {c : ConeLeaf},
    (LeafIn c (RawTerm.spine r).1 ∨ ∃ a ∈ (RawTerm.spine r).2, LeafIn c a) → LeafIn c r
  | .app f a, c, h => by
    simp only [RawTerm.spine] at h
    rcases h with h1 | ⟨x, hx, hcx⟩
    · exact .inl (leafIn_spine (r := f) (.inl h1))
    · rcases List.mem_append.mp hx with hx1 | hx2
      · exact .inl (leafIn_spine (r := f) (.inr ⟨x, hx1, hcx⟩))
      · simp only [List.mem_singleton] at hx2; subst hx2; exact .inr hcx
  | .bound _, _, h | .free _, _, h | .sort _, _, h | .const _ _, _, h
  | .lam _ _, _, h | .pi _ _, _, h | .letE _ _ _, _, h | .proj _ _ _, _, h
  | .natLit _, _, h | .strLit _, _, h => by
    simp only [RawTerm.spine, List.not_mem_nil, false_and, exists_false, or_false] at h
    exact h

/-- The constants of `bindRaw lam xs b` are exactly those of the binder types in `xs` and of `b`. -/
private theorem leafIn_bindRaw {lam : Bool} {xs : List (U32 × RawTerm)} {b : RawTerm} {c : ConeLeaf} :
    LeafIn c (bindRaw lam xs b) ↔ (∃ q ∈ xs, LeafIn c q.2) ∨ LeafIn c b := by
  induction xs with
  | nil => simp [bindRaw]
  | cons q rest ih =>
    constructor
    · intro hc
      have hstep : LeafIn c q.2 ∨ LeafIn c ((bindRaw lam rest b).close q.1 0) := by
        cases lam <;> exact hc
      rcases hstep with hq | hb
      · exact .inl ⟨q, List.mem_cons_self, hq⟩
      · rcases ih.mp (leafIn_close.mp hb) with ⟨p, hp, hcp⟩ | hcb
        · exact .inl ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
        · exact .inr hcb
    · intro hc
      have hstep : LeafIn c q.2 ∨ LeafIn c ((bindRaw lam rest b).close q.1 0) := by
        rcases hc with ⟨p, hp, hcp⟩ | hb
        · rcases List.mem_cons.mp hp with rfl | hmem
          · exact .inl hcp
          · exact .inr (leafIn_close.mpr (ih.mpr (.inl ⟨p, hmem, hcp⟩)))
        · exact .inr (leafIn_close.mpr (ih.mpr (.inr hb)))
      cases lam <;> exact hstep


/-- Peeling `n` Π-binders commutes with closing a free variable. -/
private theorem peelRaw_close : ∀ {n : Nat} {r rb : RawTerm} {x : U32} {d : Nat},
    PeelRaw (r.close x d) n rb → ∃ rb0, PeelRaw r n rb0 ∧ rb = rb0.close x (d + n)
  | 0, r, rb, x, d, h => by
    generalize ht : r.close x d = t at h
    cases h with
    | zero => exact ⟨r, .zero, by rw [← ht, Nat.add_zero]⟩
  | n + 1, r, rb, x, d, h => by
    cases r with
    | pi ra rbody =>
      simp only [RawTerm.close] at h
      cases h with
      | succ h1 =>
        obtain ⟨rb0, hp0, heq⟩ := peelRaw_close (n := n) h1
        exact ⟨rb0, .succ hp0, by rw [heq, Nat.add_right_comm, Nat.add_assoc]⟩
    | free v =>
      unfold RawTerm.close at h
      split at h <;> cases h
    | _ => simp only [RawTerm.close] at h; cases h

/-- Constants of a Π-peeled body are constants of the original raw term. -/
private theorem leafIn_peelRaw {r rb : RawTerm} {n : Nat} (h : PeelRaw r n rb) {c : ConeLeaf}
    (hc : LeafIn c rb) : LeafIn c r := by
  induction h with
  | zero => exact hc
  | succ _ ih => exact .inr (ih hc)

/-- Peeling the prefix `qs` off `bindRaw false (qs ++ pps) body` leaves only constants of `pps`
and `body`, discarding the binder domains of `qs`. -/
private theorem peelRaw_bindRaw_append {qs pps : List (U32 × RawTerm)} {body rb : RawTerm}
    (h : PeelRaw (bindRaw false (qs ++ pps) body) qs.length rb) :
    ∀ c, LeafIn c rb → (∃ q ∈ pps, LeafIn c q.2) ∨ LeafIn c body := by
  induction qs generalizing rb with
  | nil =>
    generalize ht : bindRaw false ([] ++ pps) body = t at h
    cases h with
    | zero =>
      rw [← ht]
      exact fun _ hc => leafIn_bindRaw.mp hc
  | cons q rest ih =>
    simp only [List.cons_append, List.length_cons, bindRaw, List.foldr_cons, binderRaw] at h
    cases h with
    | succ h1 =>
      obtain ⟨rb0, hp0, heq⟩ := peelRaw_close h1
      intro c hc
      rw [heq] at hc
      exact ih hp0 c (leafIn_close.mp hc)

/-- Constants of a `FieldPeel`'s opened domains and final residual are all constants of the input. -/
private theorem leafIn_fieldPeel {gs : Option inductive.Gadgets} {r rb : RawTerm}
    {pre qs : List (U32 × RawTerm)} (h : FieldPeel gs r pre qs rb) :
    (∀ q ∈ qs, ∀ c, LeafIn c q.2 → LeafIn c r) ∧ (∀ c, LeafIn c rb → LeafIn c r) := by
  induction h with
  | nil => exact ⟨fun _ hq => (by cases hq), fun _ hc => hc⟩
  | cons hun _ ih =>
    obtain ⟨g, _, hUn⟩ := hun
    refine ⟨fun q hq c hc => ?_, fun c hc => .inr (ih.2 c hc)⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · have hsub := leafIn_unannotates hUn hc
      rcases leafIn_substBlock hsub with hra | ⟨a, ha, hca⟩
      · exact .inl hra
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
        cases hca
    · exact .inr (ih.1 q hq c hc)

/-- Constants of `substBlock` with only `.free` terms are constants of the original term. -/
private theorem leafIn_substBlock_frees {r : RawTerm} {qs : List (U32 × RawTerm)} {d : Nat} {c : ConeLeaf}
    (hc : LeafIn c (r.substBlock (qs.map fun q => RawTerm.free q.1) d)) : LeafIn c r := by
  rcases leafIn_substBlock hc with hr | ⟨a, ha, hca⟩
  · exact hr
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    cases hca

/-- `ExposeStep` preserves a predicate `P` on constants whenever safe non-partial definition bodies
preserve `P`. -/
private theorem leafIn_exposeStep {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {rows : U32 → Option env.Decl} {P : ConeLeaf → Prop}
    (hDef : ∀ n d val hints, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      d.kind = .Definition val hints → P (.const n) →
      ∀ vraw, RawTermDenotes nodes val vraw → ∀ c, LeafIn c vraw → P c)
    {r r' : RawTerm} (h : ExposeStep nodes levels rows r r') (hr : ∀ c, LeafIn c r → P c) :
    ∀ c, LeafIn c r' → P c := by
  rcases h with ⟨ty, b, arg, rest, hsp, rfl⟩ | ⟨ty, v, b, hsp, rfl⟩ |
    ⟨n, us, d, val, hints, vals, V, V', hsp, hrow, hkind, hu, hp, _, _, hV, hmap, rfl⟩
  · intro c hc
    rcases leafIn_foldl_app.mp hc with hsub | ⟨x, hx, hcx⟩
    · rcases leafIn_substBlock hsub with hb | ⟨x, hx, hcx⟩
      · exact hr c (leafIn_spine (.inl (by rw [hsp]; exact .inr hb)))
      · simp only [List.mem_singleton] at hx; rcases hx with rfl
        exact hr c (leafIn_spine (.inr ⟨x, by rw [hsp]; exact List.mem_cons_self, hcx⟩))
    · exact hr c (leafIn_spine (.inr ⟨x, by rw [hsp]; exact List.mem_cons_of_mem _ hx, hcx⟩))
  · intro c hc
    rcases leafIn_foldl_app.mp hc with hsub | ⟨x, hx, hcx⟩
    · rcases leafIn_substBlock hsub with hb | ⟨x, hx, hcx⟩
      · exact hr c (leafIn_spine (.inl (by rw [hsp]; exact .inr (.inr hb))))
      · simp only [List.mem_singleton] at hx; subst hx
        exact hr c (leafIn_spine (.inl (by rw [hsp]; exact .inr (.inl hcx))))
    · exact hr c (leafIn_spine (.inr ⟨x, hx, hcx⟩))
  · intro c hc
    rcases leafIn_foldl_app.mp hc with hV' | ⟨x, hx, hcx⟩
    · have hPn : P (.const n) := hr (.const n) (leafIn_spine (.inl (by rw [hsp]; exact rfl)))
      exact hDef n d val hints hrow hu hp hkind hPn V hV c (leafIn_rawLvlMap hmap hV')
    · exact hr c (leafIn_spine (.inr ⟨x, hx, hcx⟩))

/-- `PosSteps` preserves a predicate `P` on constants in all peeled binder domains and the final
residual, given `hDef`. -/
private theorem leafIn_posSteps {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop} {P : ConeLeaf → Prop}
    (hDef : ∀ n d val hints, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      d.kind = .Definition val hints → P (.const n) →
      ∀ vraw, RawTermDenotes nodes val vraw → ∀ c, LeafIn c vraw → P c)
    {r r' : RawTerm} {ps : List (U32 × RawTerm)}
    (h : PosSteps nodes levels rows Avoid Indep r ps r') (hr : ∀ c, LeafIn c r → P c) :
    (∀ q ∈ ps, ∀ c, LeafIn c q.2 → P c) ∧ (∀ c, LeafIn c r' → P c) := by
  induction h with
  | refl => exact ⟨fun _ hq => (by cases hq), hr⟩
  | expose hexp _ ih => exact ih (leafIn_exposeStep hDef hexp hr)
  | @peel A A1 B r' x ps' _ _ hun _ ih =>
    obtain ⟨_, _, hUn⟩ := hun
    have hB : ∀ c, LeafIn c (B.substOne (.free x) 0) → P c := fun c hc => by
      rcases leafIn_substBlock hc with hb | ⟨a, ha, hca⟩
      · exact hr c (.inr hb)
      · simp only [List.mem_singleton] at ha; subst ha; cases hca
    obtain ⟨hps, hr'⟩ := ih hB
    refine ⟨fun q hq c hc => ?_, hr'⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hr c (.inl (leafIn_unannotates hUn hc))
    · exact hps q hq c hc

/-- `VarOK` is deterministic on the same term storage and local vector. -/
private theorem varOK_det {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {h : U32} {p₁ p₂ : U32 × RawTerm}
    (h₁ : VarOK nodes locals h p₁) (h₂ : VarOK nodes locals h p₂) : p₁ = p₂ := by
  obtain ⟨ty₁, val₁, hc₁, hl₁, hr₁⟩ := h₁
  obtain ⟨ty₂, val₂, hc₂, hl₂, hr₂⟩ := h₂
  have hx : p₁.1 = p₂.1 := by
    rw [hc₁] at hc₂; exact expr_ast.Node.Free.inj (Option.some.inj hc₂)
  have hty : ty₁ = ty₂ := by
    rw [← hx, hl₁] at hl₂; exact (Prod.mk.inj (Option.some.inj hl₂)).1
  have hraw : p₁.2 = p₂.2 := by
    subst hty; exact RawTermDenotes.functional hr₁ hr₂
  cases p₁; cases p₂; simp only [Prod.mk.injEq] at hx hraw ⊢; exact ⟨hx, hraw⟩

/-- List-level determinism of `VarOK`. -/
private theorem varOK_list_det {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {hs : List U32} {ps₁ ps₂ : List (U32 × RawTerm)}
    (h₁ : List.Forall₂ (VarOK nodes locals) hs ps₁)
    (h₂ : List.Forall₂ (VarOK nodes locals) hs ps₂) : ps₁ = ps₂ := by
  induction h₁ generalizing ps₂ with
  | nil => cases h₂; rfl
  | cons a _ ih =>
    cases h₂ with
    | cons b bs => rw [varOK_det a b, ih bs]

/-- Every recursive field shape certified by `CtorCert` at `.Positive` has `P`-closed constants once
its `np + k` outer binders (the parameters and preceding fields) are peeled off. -/
theorem ctorCert_shapes_leafIn {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ck0 ck' : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {ul : Lvl}
    {shapes : alloc.vec.Vec (Option (U32 × Usize))} {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))}
    {P : ConeLeaf → Prop}
    (hu : Δ.unsafe_ = false)
    (hDef : ∀ n d val hints, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      d.kind = .Definition val hints → P (.const n) →
      ∀ vraw, RawTermDenotes (termCell ck'.en.t.scope) val vraw → ∀ cn, LeafIn cn vraw → P cn)
    (hCtor : CtorCert rows W T Δ ck0 ck' c inds params levels ul .Positive shapes)
    (hRaw : CtorRaw ck'.en.t.scope (c, shapes) cr)
    (hCty : ∀ cn, LeafIn cn cr.2.1 → P cn) :
    ∀ i0, inds.val[0]? = some i0 →
      ∀ (k : Nat) (rsh : RawTerm) (nargs : Nat),
        cr.2.2[k]? = some (some (rsh, nargs)) →
        ∀ rb, PeelRaw rsh (i0.params.val + k) rb → ∀ cn, LeafIn cn rb → P cn := by
  obtain ⟨i0', xs, qsF, rfF, bodyF, rbF, hi0', -, -, -, htele, -, -⟩ := hCtor
  obtain ⟨-, hctyR, hshDen⟩ := hRaw
  intro i0 hi0
  have hi0eq : i0' = i0 := Option.some.inj (hi0'.symm.trans hi0)
  rcases hi0eq with rfl
  have hInv : ∀ {s s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))}
      {e ef : U32} {xs0 : List U32} {re : RawTerm},
      CtorTele (termCell ck'.en.t.scope)
        (CtorStep rows W T Δ ck' i0'.params params ul .Positive inds levels) s e xs0 s' ef →
      RawTermDenotes (termCell ck'.en.t.scope) e re →
      (∀ cn, LeafIn cn re → P cn) →
      (s.1.length ≤ i0'.params.val → s.2.2.val = []) →
      (i0'.params.val ≤ s.1.length → s.1.length = i0'.params.val + s.2.2.val.length) →
      (∀ (k : Nat) (i3 : U32) (nargs : Usize), s.2.2.val[k]? = some (some (i3, nargs)) →
        ∀ rsh, RawTermDenotes (termCell ck'.en.t.scope) i3 rsh →
        ∀ rb, PeelRaw rsh (i0'.params.val + k) rb → ∀ cn, LeafIn cn rb → P cn) →
      (∀ (k : Nat) (i3 : U32) (nargs : Usize), s'.2.2.val[k]? = some (some (i3, nargs)) →
        ∀ rsh, RawTermDenotes (termCell ck'.en.t.scope) i3 rsh →
        ∀ rb, PeelRaw rsh (i0'.params.val + k) rb → ∀ cn, LeafIn cn rb → P cn) := by
    intro s s' e ef xs0 re hT
    induction hT generalizing re with
    | stop _ _ => intro _ _ _ _ hS; exact hS
    | @pi s s1 s2 e a b x ef xs' hcell hstep hrest ih =>
      intro hre hreP hle hge hS
      obtain ⟨ra, rb0, rfl, hra, hrb0⟩ := raw_inv hcell hre
      obtain ⟨ck1, q, ra1, d, hs1, -, -, -, -, hra1, -, harg⟩ := hstep
      have hraEq : ra1 = ra := RawTermDenotes.functional hra1 hra
      rcases hraEq with rfl
      by_cases hlt : s.1.length < i0'.params.val
      · obtain ⟨-, -, hshEq, -⟩ := harg.1 hlt
        refine ih hrb0 (fun cn hcn => hreP cn (.inr hcn)) ?_ ?_ ?_
        · intro _; rw [hshEq]; exact hle (Nat.le_of_lt hlt)
        · intro hge1
          rw [hs1, List.length_append, List.length_singleton] at hge1 ⊢
          rw [hshEq, hle (Nat.le_of_lt hlt), List.length_nil]
          omega
        · rw [hshEq]; exact hS
      · have hge0 : i0'.params.val ≤ s.1.length := Nat.le_of_not_lt hlt
        have hlen0 : s.1.length = i0'.params.val + s.2.2.val.length := hge hge0
        obtain ⟨-, -, -, -, -, hpos⟩ := harg.2 hge0
        obtain ⟨cA, cB, nm, po, -, hposSt, -, -, -, -, -, -, -, hxN, hxL, hlocB, -, ⟨hpoOut, -⟩, hpoCases⟩ := hpos rfl
        rcases hpoCases with ⟨rfl, hshEq, -⟩ | ⟨fam, xsP, i3, pps, rfam, rfl, hshEq, -, hVarP, hFamR, hI3R⟩
        · refine ih hrb0 (fun cn hcn => hreP cn (.inr hcn)) ?_ ?_ ?_
          · intro hle1; rw [hs1, List.length_append, List.length_singleton] at hle1; omega
          · intro _
            rw [hs1, hshEq, List.length_append, List.length_append, List.length_singleton, List.length_singleton]
            omega
          · intro k i3' nargs hk rsh hrsh rb hpeel cn hcn
            rw [hshEq] at hk
            by_cases hklt : k < s.2.2.val.length
            · rw [List.getElem?_append_left hklt] at hk
              exact hS k i3' nargs hk rsh hrsh rb hpeel cn hcn
            · have hkge : s.2.2.val.length ≤ k := Nat.le_of_not_lt hklt
              rw [List.getElem?_append_right hkge] at hk
              cases hdiff : k - s.2.2.val.length with
              | zero => rw [hdiff] at hk; simp at hk
              | succ m => rw [hdiff] at hk; simp at hk
        · refine ih hrb0 (fun cn hcn => hreP cn (.inr hcn)) ?_ ?_ ?_
          · intro hle1; rw [hs1, List.length_append, List.length_singleton] at hle1; omega
          · intro _
            rw [hs1, hshEq, List.length_append, List.length_append, List.length_singleton, List.length_singleton]
            omega
          · intro k i3' nargs hk rsh hrsh rb hpeel cn hcn
            rw [hshEq] at hk
            by_cases hklt : k < s.2.2.val.length
            · rw [List.getElem?_append_left hklt] at hk
              exact hS k i3' nargs hk rsh hrsh rb hpeel cn hcn
            · have hkge : s.2.2.val.length ≤ k := Nat.le_of_not_lt hklt
              rw [List.getElem?_append_right hkge] at hk
              cases hdiff : k - s.2.2.val.length with
              | succ m => rw [hdiff] at hk; simp at hk
              | zero =>
                have hkeq : k = s.2.2.val.length := by omega
                subst hkeq
                rw [hdiff] at hk
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
                obtain ⟨rfl, rfl⟩ := hk
                have hrshEq : rsh = bindRaw false (s.1 ++ pps) rfam := RawTermDenotes.functional hrsh hI3R
                subst hrshEq
                rw [← hlen0] at hpeel
                have hOut := hpoOut hu
                obtain ⟨raw', ps, hsteps, -, -, hsome, -⟩ := hOut
                obtain ⟨hfamB, -, -, hVarB, -⟩ := hsome fam xsP rfl
                have hrfamEq : rfam = raw' := RawTermDenotes.functional hFamR (hfamB.mono hxN.cells)
                subst hrfamEq
                have hVarB' : List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) xsP.val ps := by
                  have hdrop : xsP.val.drop (alloc.vec.Vec.new U32).val.length = xsP.val := by simp [alloc.vec.Vec.new]
                  rw [hdrop] at hVarB
                  exact hVarB.imp fun _ _ hv => hv.grow hxN hlocB
                have hppsEq : pps = ps := varOK_list_det hVarP hVarB'
                subst hppsEq
                have hDefB : ∀ n d val hints, rows n = some d → d.unsafe_ = false → d.«partial» = false →
                    d.kind = .Definition val hints → P (.const n) →
                    ∀ vraw, RawTermDenotes (termCell cB.en.t.scope) val vraw → ∀ cn, LeafIn cn vraw → P cn :=
                  fun n d val hints hr hdu hdp hdk hPn vraw hvraw cn hcn =>
                    hDef n d val hints hr hdu hdp hdk hPn vraw (hvraw.mono hxN.cells) cn hcn
                have hSubP : ∀ cn, LeafIn cn (ra1.substBlock (s.1.map fun q => RawTerm.free q.1) 0) → P cn :=
                  fun cn hcn => hreP cn (.inl (leafIn_substBlock_frees hcn))
                obtain ⟨hpsP, hraw'P⟩ := leafIn_posSteps hDefB hsteps hSubP
                rcases peelRaw_bindRaw_append hpeel cn hcn with ⟨p, hp, hcp⟩ | hcf
                · exact hpsP p hp cn hcp
                · exact hraw'P cn hcf
  have hAll := hInv htele hctyR hCty (fun _ => rfl)
    (fun hge => by simp only [List.length_nil] at hge ⊢; change 0 = i0'.params.val + 0; omega)
    (fun k _ _ hk => by change ([] : List _)[k]? = _ at hk; simp at hk)
  intro k rsh nargs hk rb hpeel cn hcn
  have hkl : k < cr.2.2.length := (List.getElem?_eq_some_iff.mp hk).1
  have hshl : k < shapes.val.length := hshDen.length_eq ▸ hkl
  have hdenK := by simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hshDen).2 k hshl hkl
  have hgetCr : cr.2.2[k] = some (rsh, nargs) := Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hk)
  rw [hgetCr] at hdenK
  cases hshK : shapes.val[k] with
  | none => rw [hshK] at hdenK; exact hdenK.elim
  | some p =>
    obtain ⟨i3, nargsU⟩ := p
    rw [hshK] at hdenK
    exact hAll k i3 nargsU (by rw [List.getElem?_eq_getElem hshl, hshK]) rsh hdenK.1 rb hpeel cn hcn


/-- Every recursive field shape certified by `CtorCert` at `.Positive` has `P`-closed constants once
its `np + k` outer binders (the parameters and preceding fields) are peeled off. -/
theorem ctorCert_shapes_constIn {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ck0 ck' : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {ul : Lvl}
    {shapes : alloc.vec.Vec (Option (U32 × Usize))} {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))}
    {P : U32 → Prop}
    (hu : Δ.unsafe_ = false)
    (hDef : ∀ n d val hints, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      d.kind = .Definition val hints → P n →
      ∀ vraw, RawTermDenotes (termCell ck'.en.t.scope) val vraw → ∀ cn, ConstIn cn vraw → P cn)
    (hCtor : CtorCert rows W T Δ ck0 ck' c inds params levels ul .Positive shapes)
    (hRaw : CtorRaw ck'.en.t.scope (c, shapes) cr)
    (hCty : ∀ cn, ConstIn cn cr.2.1 → P cn) :
    ∀ i0, inds.val[0]? = some i0 →
      ∀ (k : Nat) (rsh : RawTerm) (nargs : Nat),
        cr.2.2[k]? = some (some (rsh, nargs)) →
        ∀ rb, PeelRaw rsh (i0.params.val + k) rb → ∀ cn, ConstIn cn rb → P cn := by
  let PL : ConeLeaf → Prop := fun | .const cn => P cn | .nat => True | .str => True
  have hL := ctorCert_shapes_leafIn (P := PL) hu
    (fun n d val hints hr hdu hdp hdk hPn vraw hvraw x hx => by
      cases x with
      | const cn => exact hDef n d val hints hr hdu hdp hdk hPn vraw hvraw cn (leafIn_const_iff.mp hx)
      | nat | str => trivial)
    hCtor hRaw (fun x hx => by
      cases x with
      | const cn => exact hCty cn (leafIn_const_iff.mp hx)
      | nat | str => trivial)
  intro i0 hi0 k rsh nargs hk rb hpeel cn hcn
  exact hL i0 hi0 k rsh nargs hk rb hpeel (.const cn) (leafIn_const_iff.mpr hcn)

/-! ### `MinorCert`, `RuleIn`, and `DeclOut` leaf closure -/

/-- Constants in a recursive field's induction hypothesis and decoded arguments are `P`-closed
whenever the peeled field shape is `P`-closed. -/
private theorem recIH_leafIn {gs : Option inductive.Gadgets} {np : Nat} {inds : List inductive.Ind}
    {levels : List U32} {pqs mqs oqs : List (U32 × RawTerm)} {fq : U32 × RawTerm}
    {rsh : RawTerm} {nargs : Nat} {r : RecRaw} {ihq : U32 × RawTerm} {P : ConeLeaf → Prop}
    (h : RecIH gs np inds levels pqs mqs oqs fq rsh nargs r ihq)
    (hSh : ∀ rbM, PeelRaw rsh oqs.length rbM → ∀ c, LeafIn c rbM → P c) :
    (∀ q ∈ r.2.2.2, ∀ c, LeafIn c q.2 → P c) ∧
    (∀ a ∈ r.2.2.1, ∀ c, LeafIn c a → P c) ∧
    (∀ c, LeafIn c ihq.2 → P c) := by
  obtain ⟨-, rbM, rbF, ind, mq, hpeel, hfp, -, -, -, -, -, -, hdrop, hih⟩ := h
  have hrbMP : ∀ c, LeafIn c rbM → P c := hSh rbM hpeel
  obtain ⟨hxsP, hrbFP⟩ := leafIn_fieldPeel hfp
  have hxs : ∀ q ∈ r.2.2.2, ∀ c, LeafIn c q.2 → P c := fun q hq c hc => hrbMP c (hxsP q hq c hc)
  have hidx : ∀ a ∈ r.2.2.1, ∀ c, LeafIn c a → P c := by
    intro a ha c hc
    rw [← hdrop] at ha
    have ha' : a ∈ (RawTerm.spine (rbF.substBlock ((oqs ++ r.2.2.2).map fun q => RawTerm.free q.1) 0)).2 :=
      List.mem_of_mem_drop ha
    exact hrbMP c (hrbFP c (leafIn_substBlock_frees (leafIn_spine (.inr ⟨a, ha', hc⟩))))
  refine ⟨hxs, hidx, fun c hc => ?_⟩
  rw [hih] at hc
  rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hbody
  · exact hxs q hq c hcq
  · rcases hbody with hL | hR
    · rcases leafIn_foldl_app.mp hL with hf | ⟨a, ha, hca⟩
      · cases hf
      · exact hidx a ha c hca
    · rcases leafIn_foldl_app.mp hR with hf | ⟨a, ha, hca⟩
      · cases hf
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
        cases hca

/-- `MinorWalk` lifts `P`-closure from peeled field shapes to every recursive field entry and IH. -/
private theorem minorWalk_leafIn {gs : Option inductive.Gadgets} {np : Nat} {inds : List inductive.Ind}
    {levels : List U32} {pqs mqs : List (U32 × RawTerm)} {P : ConeLeaf → Prop} :
    ∀ {oqs fqs : List (U32 × RawTerm)} {shs : List (Option (RawTerm × Nat))}
      {w : List (RecRaw × (U32 × RawTerm))},
      MinorWalk gs np inds levels pqs mqs oqs fqs shs w →
      (∀ (k : Nat) (rsh : RawTerm) (nargs : Nat), shs[k]? = some (some (rsh, nargs)) →
        ∀ rbM, PeelRaw rsh (oqs.length + k) rbM → ∀ c, LeafIn c rbM → P c) →
      ∀ rw ∈ w, (∀ q ∈ rw.1.2.2.2, ∀ c, LeafIn c q.2 → P c) ∧
        (∀ a ∈ rw.1.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ c, LeafIn c rw.2.2 → P c)
  | _, _, _, _, .nil, _, _, hw => by cases hw
  | oqs, _ :: _, _ :: shs, _, .skip hrest, hSh, rw, hw =>
    minorWalk_leafIn hrest (fun k rsh nargs hk rbM hpeel =>
      hSh (k + 1) rsh nargs (by simpa using hk) rbM (by
        simp only [List.length_append, List.length_singleton] at hpeel
        rwa [Nat.add_assoc, Nat.add_comm 1 k] at hpeel)) rw hw
  | oqs, _ :: _, _ :: shs, _, .recur hrec hrest, hSh, rw, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact recIH_leafIn hrec (fun rbM hpeel => hSh 0 _ _ rfl rbM (by rw [Nat.add_zero]; exact hpeel))
    · exact minorWalk_leafIn hrest (fun k rsh nargs hk rbM hpeel =>
        hSh (k + 1) rsh nargs (by simpa using hk) rbM (by
          simp only [List.length_append, List.length_singleton] at hpeel
          rwa [Nat.add_assoc, Nat.add_comm 1 k] at hpeel)) rw hw

/-- `MinorCert` yields `P`-closure for the minor premise type, the constructor's opened field
types, and every decoded recursive field entry. -/
private theorem minorCert_leafIn {self : inductive.Recursors} {nodes : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {gs : Option inductive.Gadgets} {n0 np : Nat}
    {inds : List inductive.Ind} {levels : List U32} {pqs mqs : List (U32 × RawTerm)}
    {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} {minor : U32}
    {args : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {op : List (U32 × RawTerm)} {P : ConeLeaf → Prop}
    (hnp : pqs.length = np)
    (hMin : MinorCert nodes locals gs n0 np inds levels pqs mqs cr minor args op)
    (hCty : ∀ c, LeafIn c cr.2.1 → P c)
    (hCname : P (.const cr.1.d.name))
    (hRecNames : ∀ n ∈ self.names.val, P (.const n))
    (hShapes : ∀ (k : Nat) (rsh : RawTerm) (nargs : Nat), cr.2.2[k]? = some (some (rsh, nargs)) →
      ∀ rbM, PeelRaw rsh (np + k) rbM → ∀ c, LeafIn c rbM → P c) :
    (∀ zq, VarOK nodes locals minor zq → ∀ c, LeafIn c zq.2 → P c) ∧
    (∀ y, RuleIn self nodes locals (cr.1, args) y →
      (∀ a ∈ y.2.1, ∀ c, LeafIn c a → P c) ∧
      (∀ q ∈ y.2.2.1, ∀ c, LeafIn c q.2 → P c) ∧
      (∀ dec ∈ y.2.2.2, P (.const dec.1) ∧ (∀ c, LeafIn c dec.2.1 → P c) ∧
        (∀ a ∈ dec.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ a ∈ dec.2.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ q ∈ dec.2.2.2.2, ∀ c, LeafIn c q.2 → P c))) := by
  obtain ⟨rbP, fqs, rbF, w, zq0, idx, ind, mq, hpeelP, -, hOpenF, -, hfp, -, -, -, -, -,
    hwalk, hRecEnt, hVarZ, hzEq, -, -, -, -, -, -⟩ := hMin
  have hrbPP : ∀ c, LeafIn c rbP → P c := fun c hc => hCty c (leafIn_peelRaw hpeelP hc)
  have hSubP : ∀ c, LeafIn c (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) → P c :=
    fun c hc => hrbPP c (leafIn_substBlock_frees hc)
  obtain ⟨hfqsP, hrbFP⟩ := leafIn_fieldPeel hfp
  have hW := minorWalk_leafIn hwalk (by rw [hnp]; exact hShapes)
  refine ⟨fun zq hzq c hc => ?_, fun y hy => ?_⟩
  · have heq := varOK_det hzq hVarZ; subst heq
    rw [hzEq] at hc
    rcases leafIn_bindRaw.mp hc with ⟨fq, hfq, hcf⟩ | h1
    · exact hSubP c (hfqsP fq hfq c hcf)
    · rcases leafIn_bindRaw.mp h1 with ⟨ihq, hihq, hci⟩ | h2
      · obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hihq
        exact (hW rw hrw).2.2 c hci
      · rcases h2 with hL | hR
        · rcases leafIn_foldl_app.mp hL with hf | ⟨a, ha, hca⟩
          · cases hf
          · have ha' := List.mem_of_mem_drop ha
            exact hSubP c (hrbFP c (leafIn_substBlock_frees (leafIn_spine (.inr ⟨a, ha', hca⟩))))
        · rcases leafIn_foldl_app.mp hR with hL2 | ⟨a, ha, hca⟩
          · rcases leafIn_foldl_app.mp hL2 with hconst | ⟨a, ha, hca⟩
            · simp only [LeafIn] at hconst; subst hconst; exact hCname
            · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; cases hca
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; cases hca
  · obtain ⟨-, hFr, hFv, -, hDec⟩ := hy
    refine ⟨fun a ha c hc => ?_, fun q hq c hc => ?_, fun dec hdec => ?_⟩
    · obtain ⟨v, hv, hden⟩ := List.Forall₂.mem_right hFr a ha
      obtain ⟨fq, _, hvF⟩ := List.Forall₂.mem_left hOpenF.1 hv
      obtain ⟨_, _, hcell, _, _⟩ := hvF
      have haEq : a = .free fq.1 := RawTermDenotes.functional hden (.free hcell)
      rw [haEq] at hc; cases hc
    · obtain ⟨v, hv, hvQ⟩ := List.Forall₂.mem_right hFv q hq
      obtain ⟨fq, hfq, hvF⟩ := List.Forall₂.mem_left hOpenF.1 hv
      have hqEq : q = fq := varOK_det hvQ hvF
      subst hqEq
      exact hSubP c (hfqsP q hfq c hc)
    · obtain ⟨el, hel, hD⟩ := List.Forall₂.mem_right hDec dec hdec
      obtain ⟨recR, hrecR, hRE⟩ := List.Forall₂.mem_left hRecEnt hel
      obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hrecR
      obtain ⟨hxsP, hidxP, -⟩ := hW rw hrw
      obtain ⟨hname, hfDen, hidxDen, hxsDen, hxsVar, -⟩ := hD
      obtain ⟨hfVar, -, hidxRE, hxsOpen⟩ := hRE
      refine ⟨hRecNames dec.1 (List.mem_of_getElem? hname), fun c hc => ?_, fun a ha c hc => ?_,
        fun a ha c hc => ?_, fun q hq c hc => ?_⟩
      · obtain ⟨_, _, hcell, _, _⟩ := hfVar
        have hEq : dec.2.1 = .free rw.1.1.1 := RawTermDenotes.functional hfDen (.free hcell)
        rw [hEq] at hc; cases hc
      · obtain ⟨hidx, hhidx, hda⟩ := List.Forall₂.mem_right hidxDen a ha
        obtain ⟨a', ha', hda'⟩ := List.Forall₂.mem_left hidxRE hhidx
        have hEq : a = a' := RawTermDenotes.functional hda hda'
        subst hEq
        exact hidxP a ha' c hc
      · obtain ⟨x, hx, hdx⟩ := List.Forall₂.mem_right hxsDen a ha
        obtain ⟨xq, _, hvx⟩ := List.Forall₂.mem_left hxsOpen.1 hx
        obtain ⟨_, _, hcell, _, _⟩ := hvx
        have hEq : a = .free xq.1 := RawTermDenotes.functional hdx (.free hcell)
        rw [hEq] at hc; cases hc
      · obtain ⟨x, hx, hvq⟩ := List.Forall₂.mem_right hxsVar q hq
        obtain ⟨xq, hxq, hvx⟩ := List.Forall₂.mem_left hxsOpen.1 hx
        have hEq : q = xq := varOK_det hvq hvx
        subst hEq
        exact hxsP q hxq c hc

/-- `DeclOut` preserves `P`-closure from parameters, motives, minors, indices, and decoded rules
to the generated recursor's type and every computation rule right-hand side. -/
private theorem declOut_leafIn {self : inductive.Recursors} {inds : List inductive.Ind}
    {N : scope_backend.Storage} {Pv Mv Miv : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    {np nInds : Usize} {k : Bool} {d : env.Decl} {ik : inductive.Ind × Nat} {P : ConeLeaf → Prop}
    (hDecl : DeclOut self inds N Pv Mv Miv
      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
      (Miv.map fun q => RawTerm.free q.1) Rs Is np nInds k d ik)
    (hPv : ∀ q ∈ Pv, ∀ c, LeafIn c q.2 → P c)
    (hMv : ∀ q ∈ Mv, ∀ c, LeafIn c q.2 → P c)
    (hMiv : ∀ q ∈ Miv, ∀ c, LeafIn c q.2 → P c)
    (hIs : ∀ iq ∈ Is, (∀ q ∈ iq.1, ∀ c, LeafIn c q.2 → P c) ∧ (∀ c, LeafIn c iq.2.1.2 → P c))
    (hRs : ∀ y ∈ Rs,
      (∀ a ∈ y.2.1, ∀ c, LeafIn c a → P c) ∧
      (∀ q ∈ y.2.2.1, ∀ c, LeafIn c q.2 → P c) ∧
      (∀ dec ∈ y.2.2.2, P (.const dec.1) ∧ (∀ c, LeafIn c dec.2.1 → P c) ∧
        (∀ a ∈ dec.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ a ∈ dec.2.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ q ∈ dec.2.2.2.2, ∀ c, LeafIn c q.2 → P c))) :
    (∀ tyRaw, RawTermDenotes (termCell N) d.ty tyRaw → ∀ c, LeafIn c tyRaw → P c) ∧
    (∀ np' ni' nm' nmin' rules k' ind, d.kind = .Recursor np' ni' nm' nmin' rules k' ind →
      ∀ r ∈ rules.val, ∀ rhsRaw, RawTermDenotes (termCell N) r.rhs rhsRaw → ∀ c, LeafIn c rhsRaw → P c) := by
  obtain ⟨iq, hiq, -, -, -, -, htyDen, rules0, hkind0, hRules⟩ := hDecl
  obtain ⟨hIq1, hIq21⟩ := hIs iq (List.mem_of_getElem? hiq)
  refine ⟨fun tyRaw htr c hc => ?_, fun np' ni' nm' nmin' rules k' ind hk r hr rhsRaw hrr c hc => ?_⟩
  · have hEq := RawTermDenotes.functional htr htyDen; subst hEq
    unfold recTyRaw at hc
    rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
    · exact hPv q hq c hcq
    · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
      · exact hMv q hq c hcq
      · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
        · exact hMiv q hq c hcq
        · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
          · exact hIq1 q hq c hcq
          · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
            · simp only [List.mem_singleton] at hq; subst hq; exact hIq21 c hcq
            · rcases hc with hL | hR
              · rcases leafIn_foldl_app.mp hL with hf | ⟨a, ha, hca⟩
                · cases hf
                · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; cases hca
              · cases hR
  · rw [hkind0] at hk; cases hk
    obtain ⟨yk, hyk, hro⟩ := List.Forall₂.mem_left hRules hr
    have hyMem : yk.1 ∈ Rs := by
      have hfil : yk.1 ∈ Rs.filter (fun y => decide (y.1.induct = ik.1.d.name)) :=
        List.fst_mem_of_mem_zipIdx hyk
      exact (List.mem_filter.mp hfil).1
    obtain ⟨hFrP, hFvP, hDecP⟩ := hRs yk.1 hyMem
    obtain ⟨-, -, m, hm, hruDen⟩ := hro
    have hEq := RawTermDenotes.functional hrr hruDen; subst hEq
    unfold ruleRaw at hc
    rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
    · exact hPv q hq c hcq
    · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
      · exact hMv q hq c hcq
      · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
        · exact hMiv q hq c hcq
        · rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | hc
          · exact hFvP q hq c hcq
          · rcases leafIn_foldl_app.mp hc with hmf | ⟨a, ha, hca⟩
            · obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hm)
              cases hmf
            · rcases List.mem_append.mp ha with hfr | hih
              · exact hFrP a hfr c hca
              · obtain ⟨dec, hdec, rfl⟩ := List.mem_map.mp hih
                obtain ⟨hD1, hD21, hD221, hD2221, hD2222⟩ := hDecP dec hdec
                unfold ihRaw at hca
                rcases leafIn_bindRaw.mp hca with ⟨q, hq, hcq⟩ | hbody
                · exact hD2222 q hq c hcq
                · rcases hbody with hL | hR
                  · rcases leafIn_foldl_app.mp hL with hconst | ⟨x, hx, hcx⟩
                    · simp only [LeafIn] at hconst; subst hconst; exact hD1
                    · rcases List.mem_append.mp hx with hpre | hidx
                      · rcases List.mem_append.mp hpre with hPM | hMi
                        · rcases List.mem_append.mp hPM with hP | hM
                          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hP; cases hcx
                          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hM; cases hcx
                        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hMi; cases hcx
                      · exact hD221 x hidx c hcx
                  · rcases leafIn_foldl_app.mp hR with hf | ⟨x, hx, hcx⟩
                    · exact hD21 c hf
                    · exact hD2221 x hx c hcx

/-! ### `ConeWorld` monotonicity and `LocalsAllowed` bridge -/

/-- A term of the arena whose raw term has every leaf satisfying `P`. -/
def RawLeafIn (nodes : scope_backend.Storage) (e : U32) (P : ConeLeaf → Prop) : Prop :=
  ∃ raw, RawTermDenotes (termCell nodes) e raw ∧ ∀ x, LeafIn x raw → P x

private def LocalsLeafIn (nodes : scope_backend.Storage) (locals : List (U32 × Option U32))
    (P : ConeLeaf → Prop) (F : Nat → Prop) : Prop :=
  ∀ k ty val, locals[k]? = some (ty, val) → F k →
    RawLeafIn nodes ty P ∧ ∀ e, val = some e → RawLeafIn nodes e P

private theorem RawLeafIn.mono {a b : scope_backend.Storage} {e : U32} {P : ConeLeaf → Prop}
    (h : RawLeafIn a e P) (hx : TermArenasExtend a b) : RawLeafIn b e P := by
  obtain ⟨raw, hr, hp⟩ := h
  exact ⟨raw, hr.mono hx.cells, hp⟩

private theorem RawLeafIn.of_raw {nodes : scope_backend.Storage} {e : U32} {raw : RawTerm} {P : ConeLeaf → Prop}
    (h : RawLeafIn nodes e P) (hr : RawTermDenotes (termCell nodes) e raw) : ∀ x, LeafIn x raw → P x := by
  obtain ⟨raw', hr', hp⟩ := h
  rw [RawTermDenotes.functional hr hr']; exact hp

private theorem LocalsLeafIn.grow {a b : scope_backend.Storage} {L L' : List (U32 × Option U32)}
    {P : ConeLeaf → Prop} {F : Nat → Prop} (h : LocalsLeafIn a L P F) (hx : TermArenasExtend a b)
    (hl : ∃ added, L' = L ++ added) (hF : ∀ i, F i → i < L.length) : LocalsLeafIn b L' P F := by
  obtain ⟨added, rfl⟩ := hl
  intro k ty val hk hFk
  rw [List.getElem?_append_left (hF k hFk)] at hk
  obtain ⟨hty, hval⟩ := h k ty val hk hFk
  exact ⟨hty.mono hx, fun e he => (hval e he).mono hx⟩

private theorem LocalsLeafIn.push {a : scope_backend.Storage} {L : List (U32 × Option U32)}
    {P : ConeLeaf → Prop} {F : Nat → Prop} {ty : U32} (h : LocalsLeafIn a L P F)
    (hF : ∀ i, F i → i < L.length) (hty : RawLeafIn a ty P) :
    LocalsLeafIn a (L ++ [(ty, none)]) P (fun i => F i ∨ i = L.length) := by
  intro k t0 val hk hFk
  rcases hFk with hFk | rfl
  · rw [List.getElem?_append_left (hF k hFk)] at hk
    exact h k t0 val hk hFk
  · rw [List.getElem?_append_right (le_refl _)] at hk
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨hty, fun _ he => by cases he⟩

private theorem engineWorld_decl_eq_of_env {en₁ en₂ : nbe.Engine} (h : en₁.env = en₂.env) :
    (engineWorld en₁).decl = (engineWorld en₂).decl := by
  funext n
  classical
  have hg : ∀ e₁ e₂ : env.Environment, e₁ = e₂ →
      (if h1 : ∃ d, e₁.get_opt n = Result.ok (some d) then some (declInfo h1.choose) else none) =
      (if h2 : ∃ d, e₂.get_opt n = Result.ok (some d) then some (declInfo h2.choose) else none) := by
    intro _ _ rfl; rfl
  exact hg en₁.env en₂.env h

private theorem allowedLeaf_of_decl_eq {W₁ W₂ : World} {K : U32 → Prop}
    {AllowNat AllowStr : Prop} (h : W₁.decl = W₂.decl) {x : ConeLeaf} :
    AllowedLeaf W₁ K AllowNat AllowStr x ↔ AllowedLeaf W₂ K AllowNat AllowStr x := by
  cases x with
  | const c => simp only [AllowedLeaf, SafeAllowed, SafeDecl, h]
  | nat | str => exact Iff.rfl

private theorem allowedLeaf_of_env_eq {en₁ en₂ : nbe.Engine} {K : U32 → Prop}
    {AllowNat AllowStr : Prop} (h : en₁.env = en₂.env) {x : ConeLeaf} :
    AllowedLeaf (engineWorld en₁) K AllowNat AllowStr x ↔ AllowedLeaf (engineWorld en₂) K AllowNat AllowStr x :=
  allowedLeaf_of_decl_eq (engineWorld_decl_eq_of_env h)

private theorem evalAllowed_of_decl_known_eq {W₁ W₂ : World} {K : U32 → Prop} {AllowNat : Prop}
    (hd : W₁.decl = W₂.decl) (hk : W₁.known = W₂.known) {c : U32} :
    EvalAllowed W₁ K AllowNat c ↔ EvalAllowed W₂ K AllowNat c := by
  have hcls : ∀ cl, W₁.ClassIs c cl ↔ W₂.ClassIs c cl := fun cl => by
    simp only [Nbe.World.ClassIs, Nbe.World.cls, hd]
  simp only [EvalAllowed, SafeAllowed, SafeDecl, hd, hk, hcls]

private theorem evalLeaf_of_decl_known_eq {W₁ W₂ : World} {K : U32 → Prop}
    {AllowNat AllowStr : Prop} (hd : W₁.decl = W₂.decl) (hk : W₁.known = W₂.known) {x : ConeLeaf} :
    EvalLeaf W₁ K AllowNat AllowStr x ↔ EvalLeaf W₂ K AllowNat AllowStr x := by
  cases x with
  | const c => exact evalAllowed_of_decl_known_eq hd hk
  | nat | str => exact Iff.rfl

private theorem evalLeaf_of_env_known_eq {en₁ en₂ : nbe.Engine} {K : U32 → Prop}
    {AllowNat AllowStr : Prop} (he : en₁.env = en₂.env) (hk : en₁.known = en₂.known) {x : ConeLeaf} :
    EvalLeaf (engineWorld en₁) K AllowNat AllowStr x ↔ EvalLeaf (engineWorld en₂) K AllowNat AllowStr x :=
  evalLeaf_of_decl_known_eq (engineWorld_decl_eq_of_env he) (by simp only [engineWorld, hk])

private theorem goodVal_mono_free_aux {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop}
    {F₁ F₂ : Nat → Prop} (hF : ∀ i, F₁ i → F₂ i) :
    ∀ n : Nat,
      (∀ h : CHead, sizeOf h < n → GoodHead W K P_proj AllowNat AllowStr F₁ h → GoodHead W K P_proj AllowNat AllowStr F₂ h) ∧
      (∀ v : CVal, sizeOf v < n → GoodVal W K P_proj AllowNat AllowStr F₁ v → GoodVal W K P_proj AllowNat AllowStr F₂ v) ∧
      (∀ args : List CVal, sizeOf args < n → GoodSpine W K P_proj AllowNat AllowStr F₁ args → GoodSpine W K P_proj AllowNat AllowStr F₂ args) ∧
      (∀ (P : Nat → Prop) (j : Nat) (args : List CVal), sizeOf args < n →
        GoodRecSpine W K P_proj AllowNat AllowStr F₁ P j args → GoodRecSpine W K P_proj AllowNat AllowStr F₂ P j args) ∧
      (∀ (P : Nat → Prop) (k : Nat) (cs : List (Option CVal)), sizeOf cs < n →
        GoodCellsFor W K P_proj AllowNat AllowStr F₁ P k cs → GoodCellsFor W K P_proj AllowNat AllowStr F₂ P k cs)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihH, ihV, ihS, ihR, ihC⟩ := goodVal_mono_free_aux hF n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h hs hg
      cases h with
      | rigid _ ty => exact ihV ty (by simp at hs; omega) hg
      | loc _ _ ty _ =>
        exact ⟨hF _ hg.1, ihV ty (by simp at hs; omega) hg.2.1,
          fun e he => ⟨constAllowed_mono_free hF (hg.2.2 e he).1, (hg.2.2 e he).2⟩⟩
      | const _ _ _ => exact hg
      | proj _ _ recv => exact ⟨hg.1, ihV recv (by simp at hs; omega) hg.2⟩
      | stuck fn => exact ihV fn (by simp at hs; omega) hg
      | letVal v ty => exact ⟨ihV v (by simp at hs; omega) hg.1, ihV ty (by simp at hs; omega) hg.2⟩
    · intro v hs hg
      cases v with
      | neutral h args =>
        refine ⟨ihH h (by simp at hs; omega) hg.1, ?_⟩
        cases h with
        | const _ _ _ => exact ihR _ 0 args (by simp at hs; omega) hg.2
        | rigid _ _ => exact ihS args (by simp at hs; omega) hg.2
        | loc _ _ _ _ => exact ihS args (by simp at hs; omega) hg.2
        | proj _ _ _ => exact ihS args (by simp at hs; omega) hg.2
        | stuck _ => exact ihS args (by simp at hs; omega) hg.2
        | letVal _ _ => exact ihS args (by simp at hs; omega) hg.2
      | lam _ σ _ =>
        cases σ with
        | mk _ cs =>
          rcases hg with ⟨hd, hb, hcd, hcb⟩ | ⟨k, oa, fv, xa, ht, ho, hf, hc⟩
          · exact .inl ⟨⟨constAllowed_mono_free hF hd.1, hd.2⟩, ⟨constAllowed_mono_free hF hb.1, hb.2⟩,
              ihC _ 0 cs (by simp at hs; omega) hcd, ihC _ 0 cs (by simp at hs; omega) hcb⟩
          · exact .inr ⟨k, oa, fv, xa, ht, ho, hf, ihC _ 0 cs (by simp at hs; omega) hc⟩
      | pi _ σ _ =>
        cases σ with
        | mk _ cs =>
          exact ⟨⟨constAllowed_mono_free hF hg.1.1, hg.1.2⟩, ⟨constAllowed_mono_free hF hg.2.1.1, hg.2.1.2⟩,
            ihC _ 0 cs (by simp at hs; omega) hg.2.2.1, ihC _ 0 cs (by simp at hs; omega) hg.2.2.2⟩
      | lamType _ _ _ => exact hg
      | sort _ => trivial
      | nat _ => exact hg
      | str _ => exact hg
      | unused => trivial
    · intro args hs hg
      cases args with
      | nil => trivial
      | cons a rest =>
        exact ⟨ihV a (by simp at hs; omega) hg.1, ihS rest (by simp at hs; omega) hg.2⟩
    · intro P j args hs hg
      cases args with
      | nil => trivial
      | cons a rest =>
        exact ⟨fun hp => ihV a (by simp at hs; omega) (hg.1 hp),
          ihR P (j + 1) rest (by simp at hs; omega) hg.2⟩
    · intro P k cs hs hg
      cases cs with
      | nil => trivial
      | cons o rest =>
        cases o with
        | none => exact ihC P (k + 1) rest (by simp at hs; omega) hg
        | some a =>
          exact ⟨fun hp => ihV a (by simp at hs; omega) (hg.1 hp),
            ihC P (k + 1) rest (by simp at hs; omega) hg.2⟩

private theorem goodVal_mono_free {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop}
    {F₁ F₂ : Nat → Prop} (hF : ∀ i, F₁ i → F₂ i) (v : CVal) :
    GoodVal W K P_proj AllowNat AllowStr F₁ v → GoodVal W K P_proj AllowNat AllowStr F₂ v :=
  (goodVal_mono_free_aux hF (sizeOf v + 1)).2.1 v (Nat.lt_succ_self _)

/-- `PhysApps` lifts along node-table extension. -/
private theorem physApps_mono {n₁ n₂ : U32 → Option expr_ast.Node}
    (hsub : ∀ e x, n₁ e = some x → n₂ e = some x) {f : U32} {args : List U32} {e : U32}
    (h : PhysApps n₁ f args e) : PhysApps n₂ f args e := by
  induction h with
  | nil => exact .nil
  | snoc _ happ ih => exact .snoc ih (hsub _ _ happ)

/-- `LamsTo` lifts along `WorldExtends`. -/
private theorem lamsTo_mono {W₁ W₂ : World} (hX : WorldExtends W₁ W₂)
    {k : Nat} {e b : U32} (h : LamsTo W₁ e k b) : LamsTo W₂ e k b := by
  induction h with
  | zero => exact .zero
  | succ hn _ ih => exact .succ (hX.node _ _ hn) ih

/-- `CTermConsts` transfers back from an extended node table whenever `e` already decodes in the
smaller term store. -/
private theorem cTermConsts_back {n₁ n₂ : U32 → Option expr_ast.Node} {nodes₁ : Nat → Option expr_ast.Node}
    (hsub : ∀ e x, n₁ e = some x → n₂ e = some x) (hn : ∀ e, n₁ e = nodes₁ e.val)
    {e c : U32} (h : CTermConsts n₂ e c) :
    ∀ {raw : RawTerm}, RawTermDenotes nodes₁ e raw → CTermConsts n₁ e c := by
  induction h with
  | const h0 =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    exact .const ((hn _).trans hnd)
  | appL h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, hf, _⟩ := raw_inv hnd hr
    exact .appL ((hn _).trans hnd) (ih hf)
  | appR h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, _, ha⟩ := raw_inv hnd hr
    exact .appR ((hn _).trans hnd) (ih ha)
  | lamDom h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, hd, _⟩ := raw_inv hnd hr
    exact .lamDom ((hn _).trans hnd) (ih hd)
  | lamBody h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, _, hb⟩ := raw_inv hnd hr
    exact .lamBody ((hn _).trans hnd) (ih hb)
  | piDom h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, hd, _⟩ := raw_inv hnd hr
    exact .piDom ((hn _).trans hnd) (ih hd)
  | piBody h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, _, hb⟩ := raw_inv hnd hr
    exact .piBody ((hn _).trans hnd) (ih hb)
  | letTy h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, _, ht, _, _⟩ := raw_inv hnd hr
    exact .letTy ((hn _).trans hnd) (ih ht)
  | letVal h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, _, _, hv, _⟩ := raw_inv hnd hr
    exact .letVal ((hn _).trans hnd) (ih hv)
  | letBody h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, _, _, _, _, hb⟩ := raw_inv hnd hr
    exact .letBody ((hn _).trans hnd) (ih hb)
  | projRecv h0 _ ih =>
    intro raw hr
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hr
    have h2 := hsub _ _ ((hn _).trans hnd)
    rw [h0] at h2; cases h2
    obtain ⟨_, _, hs⟩ := raw_inv hnd hr
    exact .projRecv ((hn _).trans hnd) (ih hs)

/-- `ConeEvalWorld` is preserved across any `QuotePost` when `P_proj` is preserved pointwise. -/
private theorem ConeEvalWorld.of_quotePost {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {K P P' : U32 → Prop} {AllowNat AllowStr : Prop}
    (hCW : ConeEvalWorld (engineWorld en) K P AllowNat AllowStr) (ho : OuterOK rows en)
    (hq : QuotePost rows G Δ en en' G') (hP : ∀ c, P c → P' c) :
    ConeEvalWorld (engineWorld en') K P' AllowNat AllowStr := by
  have hdeclEq : (engineWorld en').decl = (engineWorld en).decl :=
    engineWorld_decl_eq_of_env hq.env
  have hknownEq : (engineWorld en').known = (engineWorld en).known := by
    simp only [engineWorld, hq.known]
  have hSafeEq : ∀ c, SafeDecl (engineWorld en') c ↔ SafeDecl (engineWorld en) c := by
    intro c; simp only [SafeDecl, hdeclEq]
  have hSafeAlEq : ∀ c, SafeAllowed (engineWorld en') K c ↔ SafeAllowed (engineWorld en) K c := by
    intro c; simp only [SafeAllowed, hSafeEq]
  have hEvalAlEq : ∀ c, EvalAllowed (engineWorld en') K AllowNat c ↔ EvalAllowed (engineWorld en) K AllowNat c :=
    fun c => evalAllowed_of_decl_known_eq hdeclEq hknownEq
  have hCA : ∀ e, TermClosed en.t e →
      Allowed (engineWorld en) K P AllowNat AllowStr (fun _ => False) e →
      Allowed (engineWorld en') K P' AllowNat AllowStr (fun _ => False) e := by
    intro e hcl hal
    obtain ⟨raw, hr, hfb⟩ := hcl
    have hsc := RawScoped.of_closed (F := fun _ => False) ⟨raw, hr, hfb⟩ hq.xN
    refine ⟨⟨fun c hc => (hEvalAlEq c).mpr (hal.1.1 c (cTermConsts_back (fun x y h => hq.xN.cells x.val y h) (fun _ => rfl) hc hr)),
      fun i hi => ?_,
      fun hnat => hal.1.2.2.1 ((termHasLit_nat_iff_leafIn (fun _ => rfl) hr).mpr ((termHasLit_nat_iff_leafIn (fun _ => rfl) (hr.mono hq.xN.cells)).mp hnat)),
      fun hstr => hal.1.2.2.2 ((cTermHasStr_iff_leafIn (fun _ => rfl) hr).mpr ((cTermHasStr_iff_leafIn (fun _ => rfl) (hr.mono hq.xN.cells)).mp hstr))⟩,
      fun c hc => (hal.2 c (cTermNames_back (fun x y h => hq.xN.cells x.val y h) (fun _ => rfl) hc hr)).imp
        (hEvalAlEq c).mpr (hP c)⟩
    obtain ⟨v, _, hv⟩ := freeIn_of_cTermFrees (fun _ => rfl) hi (hr.mono hq.xN.cells)
    exact hsc.of_raw (hr.mono hq.xN.cells) v hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hCW.strToNat, ?_, ?_⟩
  · intro n d val hints hd hs hKn hk
    rw [hdeclEq] at hd
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some ho.env.table hd
    exact hCA val (ho.env.valueClosed n d' val hints hr hk).toTermClosed (hCW.defVal n _ val hints hd hs hKn hk)
  · intro n d np ni nm nmin rules k ind r hd hs hKn hk hrMem
    rw [hdeclEq] at hd
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some ho.env.table hd
    exact hCA r.rhs (ho.env.rhsClosed n d' np ni nm nmin rules k ind r hr hk hrMem)
      (hCW.recSafeRhs n _ np ni nm nmin rules k ind r hd hs hKn hk hrMem)
  · intro n d np ni nm nmin rules k ind hd hk
    rw [hdeclEq] at hd
    exact hP ind (hCW.recOwner n d np ni nm nmin rules k ind hd hk)
  · intro n d np ni nm nmin rules k ind r hd hns hk hrMem
    rw [hdeclEq] at hd
    obtain ⟨body, mvar, fvars, ihs, mj, hlams, happs, hmvar, hmj, hfvs, hihs⟩ :=
      hCW.recUnsafeShape n d np ni nm nmin rules k ind r hd hns hk hrMem
    refine ⟨body, mvar, fvars, ihs, mj, lamsTo_mono hq.wx hlams,
      physApps_mono (fun _ _ h => hq.wx.node _ _ h) happs, hq.wx.node _ _ hmvar, hmj,
      fun fv hfv => by obtain ⟨fj, hfj, hlt⟩ := hfvs fv hfv; exact ⟨fj, hq.wx.node _ _ hfj, hlt⟩,
      fun ih hih => ?_⟩
    obtain ⟨xlen, outerArgs, fvar, xargs,
      ⟨b0, hd0, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
        hl0, ha0, hhd0, hns0, htd0, htk0, hoa0, hia0, hob0, hfa0, hfb0, hxb0⟩, hused⟩ := hihs ih hih
    refine ⟨xlen, outerArgs, fvar, xargs,
      ⟨b0, hd0, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
        lamsTo_mono hq.wx hl0, physApps_mono (fun _ _ h => hq.wx.node _ _ h) ha0,
        hq.wx.node _ _ hhd0, fun hs' => hns0 ((hSafeEq target).mp hs'), by rw [hdeclEq]; exact htd0,
        htk0, hoa0, hia0,
        fun a ha => by obtain ⟨j, hj, hle⟩ := hob0 a ha; exact ⟨j, hq.wx.node _ _ hj, hle⟩,
        physApps_mono (fun _ _ h => hq.wx.node _ _ h) hfa0,
        by obtain ⟨fj, hfj, hle⟩ := hfb0; exact ⟨fj, hq.wx.node _ _ hfj, hle⟩,
        fun xa hxa => by obtain ⟨xj, hxj⟩ := hxb0 xa hxa; exact ⟨xj, hq.wx.node _ _ hxj⟩⟩,
      fun i hi => hused i ?_⟩
    rcases hi with ⟨a, ha, j, hj, hle, rfl⟩ | ⟨fj, hfj, hle, rfl⟩ | ⟨xa, hxa, xj, xj0, hle, rfl⟩
    · obtain ⟨j0, hj0, hle0⟩ := hob0 a ha
      have hjeq := Option.some.inj ((hq.wx.node _ _ hj0).symm.trans hj)
      cases hjeq
      exact .inl ⟨a, ha, j, hj0, hle, rfl⟩
    · obtain ⟨fj0, hfj0, _⟩ := hfb0
      have hjeq := Option.some.inj ((hq.wx.node _ _ hfj0).symm.trans hfj)
      cases hjeq
      exact .inr (.inl ⟨fj, hfj0, hle, rfl⟩)
    · obtain ⟨xj1, hxj1⟩ := hxb0 xa hxa
      have hjeq := Option.some.inj ((hq.wx.node _ _ hxj1).symm.trans xj0)
      cases hjeq
      exact .inr (.inr ⟨xa, hxa, xj, hxj1, hle, rfl⟩)
  · intro n d np ni nm nmin rules ind r hd hk hrMem
    rw [hdeclEq] at hd
    exact hCW.recKZero n d np ni nm nmin rules ind r hd hk hrMem
  · refine ⟨fun n hn => (hSafeAlEq n).mpr (hCW.knownAllowed.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hCW.knownAllowed.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hCW.knownAllowed.2.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hCW.knownAllowed.2.2.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hCW.knownAllowed.2.2.2.2 n (by rwa [hknownEq] at hn))⟩
  · intro hstr
    have hS := hCW.strAllowed hstr
    exact ⟨fun n hn => (hSafeAlEq n).mpr (hS.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hS.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hS.2.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hS.2.2.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hS.2.2.2.2.1 n (by rwa [hknownEq] at hn)),
      fun n hn => (hSafeAlEq n).mpr (hS.2.2.2.2.2 n (by rwa [hknownEq] at hn))⟩
  · intro n hnAl hcls hauth
    obtain ⟨⟨op, st, hnm, hop⟩, hmatch⟩ := hauth
    have hnm0 : nbe.View.name (engineView en) n = Result.ok st := by
      simpa [nbe.View.name, engineView, hq.env] using hnm
    have hmatch0 : NativeMatch en.t en.env en.context n :=
      NativeMatch.shrink ho.store ho.levels ho.env hq.xN hq.xL (by rwa [hq.env, hq.context] at hmatch)
    have hcls0 : (engineWorld en).ClassIs n .Definition := by
      unfold Nbe.World.ClassIs Nbe.World.cls at hcls ⊢
      rwa [hdeclEq] at hcls
    exact hCW.nativeToNat n ((hSafeAlEq n).mp hnAl) hcls0 ⟨⟨op, st, hnm0, hop⟩, hmatch0⟩
  · rcases hCW.natSuccNotSingleCtor with h | h
    · exact .inl h
    · exact .inr fun ind d np ni ctors rec refl nst all res idx ctor hdi hk hclen hctor =>
        by rw [hknownEq]; exact h ind d np ni ctors rec refl nst all res idx ctor (by rwa [← hdeclEq]) hk hclen hctor

/-- `ConeWorld` is preserved across any `QuotePost` (term/level arena growth with unchanged
environment and known-name table). -/
private theorem ConeWorld.of_quotePost {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (hCW : ConeWorld (engineWorld en) K AllowNat AllowStr) (ho : OuterOK rows en)
    (hq : QuotePost rows G Δ en en' G') :
    ConeWorld (engineWorld en') K AllowNat AllowStr := by
  have hdeclEq : (engineWorld en').decl = (engineWorld en).decl :=
    engineWorld_decl_eq_of_env hq.env
  have hknownEq : (engineWorld en').known = (engineWorld en).known := by
    simp only [engineWorld, hq.known]
  have hSafeEq : ∀ c, SafeDecl (engineWorld en') c ↔ SafeDecl (engineWorld en) c := by
    intro c; simp only [SafeDecl, hdeclEq]
  have hEvalAlEq : ∀ c, EvalAllowed (engineWorld en') K AllowNat c ↔ EvalAllowed (engineWorld en) K AllowNat c :=
    fun c => evalAllowed_of_decl_known_eq hdeclEq hknownEq
  refine {
    toConeEvalWorld := hCW.toConeEvalWorld.of_quotePost ho hq (fun _ h => h),
    declTy := ?_, indCtorAllowed := ?_ }
  · intro n d hd hs hKn
    rw [hdeclEq] at hd
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some ho.env.table hd
    obtain ⟨raw, hraw, hfb⟩ := ho.env.tyClosed n d' hr
    have hsc := RawScoped.of_closed (F := fun _ => False) ⟨raw, hraw, hfb⟩ hq.xN
    have hca := hCW.declTy n _ hd hs hKn
    refine ⟨fun c hc => (hEvalAlEq c).mpr (hca.1 c (cTermConsts_back (fun x y h => hq.xN.cells x.val y h) (fun _ => rfl) hc hraw)),
      fun i hi => ?_,
      fun hnat => hca.2.2.1 ((termHasLit_nat_iff_leafIn (fun _ => rfl) hraw).mpr ((termHasLit_nat_iff_leafIn (fun _ => rfl) (hraw.mono hq.xN.cells)).mp hnat)),
      fun hstr => hca.2.2.2 ((cTermHasStr_iff_leafIn (fun _ => rfl) hraw).mpr ((cTermHasStr_iff_leafIn (fun _ => rfl) (hraw.mono hq.xN.cells)).mp hstr))⟩
    obtain ⟨v, _, hv⟩ := freeIn_of_cTermFrees (fun _ => rfl) hi (hraw.mono hq.xN.cells)
    exact hsc.of_raw (hraw.mono hq.xN.cells) v hv
  · intro n d np ni ctors rec refl nst all res idx ctor hd hs hKn hk hct
    rw [hdeclEq] at hd
    obtain ⟨hsC, hKC⟩ := hCW.indCtorAllowed n d np ni ctors rec refl nst all res idx ctor hd hs hKn hk hct
    exact ⟨(hSafeEq ctor).mpr hsC, hKC⟩

/-- Either a full typed `ConeWorld` or a direct operational `ConeEvalWorld` with `P_proj := EvalAllowed`. -/
private abbrev ConeHyp (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) : Prop :=
  ConeWorld W K AllowNat AllowStr ∨ ConeEvalWorld W K (EvalAllowed W K AllowNat) AllowNat AllowStr

private theorem ConeHyp.of_quotePost {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (hCH : ConeHyp (engineWorld en) K AllowNat AllowStr) (ho : OuterOK rows en)
    (hq : QuotePost rows G Δ en en' G') :
    ConeHyp (engineWorld en') K AllowNat AllowStr :=
  match hCH with
  | .inl hCW => .inl (hCW.of_quotePost ho hq)
  | .inr hCE => .inr (hCE.of_quotePost ho hq (fun c hc =>
      (evalAllowed_of_decl_known_eq (engineWorld_decl_eq_of_env hq.env) (by simp [engineWorld, hq.known])).mpr hc))

/-- A scoped term with `RawLeafIn (EvalLeaf W K AllowNat AllowStr)` satisfies `TermAllowed`. -/
private theorem rawLeafIn_to_termAllowed {en : nbe.Engine} {e : U32} {K : U32 → Prop}
    {AllowNat AllowStr : Prop} {F : Nat → Prop}
    (hR : RawScoped en.t.scope e F)
    (hC : RawLeafIn en.t.scope e (EvalLeaf (engineWorld en) K AllowNat AllowStr)) :
    TermAllowed (engineWorld en) K AllowNat AllowStr F e := by
  obtain ⟨raw, hr, hf⟩ := hR
  have hn : ∀ u : U32, (engineWorld en).node u = termCell en.t.scope u.val := fun _ => rfl
  refine ⟨fun c hc => hC.of_raw hr (.const c) (leafIn_const_iff.mpr (constIn_of_cTermNames hn hc hr)),
    fun i hi => ?_,
    fun hnat => hC.of_raw hr .nat ((termHasLit_nat_iff_leafIn hn hr).mp hnat),
    fun hstr => hC.of_raw hr .str ((cTermHasStr_iff_leafIn hn hr).mp hstr)⟩
  obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees hn hi hr
  exact hf v hv

/-- `TermAllowed` implies `RawLeafIn` with `EvalLeaf` on any decoding term. -/
private theorem rawLeafIn_of_termAllowed {en : nbe.Engine} {e : U32} {raw : RawTerm}
    {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    (hr : RawTermDenotes (termCell en.t.scope) e raw)
    (h : TermAllowed (engineWorld en) K AllowNat AllowStr F e) :
    RawLeafIn en.t.scope e (EvalLeaf (engineWorld en) K AllowNat AllowStr) := by
  have hn : ∀ u : U32, (engineWorld en).node u = termCell en.t.scope u.val := fun _ => rfl
  refine ⟨raw, hr, fun x hx => ?_⟩
  cases x with
  | const c => exact h.1 c (cTermNames_of_constIn hn hr (leafIn_const_iff.mp hx))
  | nat => exact h.2.2.1 ((termHasLit_nat_iff_leafIn hn hr).mpr hx)
  | str => exact h.2.2.2 ((cTermHasStr_iff_leafIn hn hr).mpr hx)

/-- Strong-induction bridge from `LocalsScoped` + `LocalsLeafIn` on `en.locals` to
`LocalsAllowedFor` on `G.locals` in any `ConeEvalWorld`. -/
private theorem localsAllowed_of_rawLeafIn {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    (hinv : Inv (engineWorld en) G Δ en)
    (hCW : ConeEvalWorld (engineWorld en) K P_proj AllowNat AllowStr)
    (hs : LocalsScoped en.t.scope en.locals.val F)
    (hc : LocalsLeafIn en.t.scope en.locals.val (EvalLeaf (engineWorld en) K AllowNat AllowStr) F) :
    LocalsAllowedFor (engineWorld en) G.locals Δ.context K P_proj AllowNat AllowStr F := by
  have hk : ∀ k, ∀ lid l, G.locals Δ.context lid = some l → l.index = k → F k →
      GoodVal (engineWorld en) K P_proj AllowNat AllowStr (fun i => F i ∧ i < k) l.ty ∧
        ∀ e, l.value = some e → Allowed (engineWorld en) K P_proj AllowNat AllowStr (fun i => F i ∧ i < k) e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro lid l hl hlk hFk
      obtain ⟨tyExpr, hget, hev⟩ := hinv.extra.openLocals lid l hl
      rw [hlk] at hget
      obtain ⟨hty, hval⟩ := hs k tyExpr l.value hget hFk
      obtain ⟨cty, cval⟩ := hc k tyExpr l.value hget hFk
      have hLoc : LocalsAllowedFor (engineWorld en) G.locals Δ.context K P_proj AllowNat AllowStr (fun i => F i ∧ i < k) := by
        intro lid' l' hl' hF'
        obtain ⟨h1, h2⟩ := ih l'.index hF'.2 lid' l' hl' rfl hF'.1
        have hm : ∀ i, (F i ∧ i < l'.index) → F i ∧ i < k := fun i hi => ⟨hi.1, by omega⟩
        exact ⟨goodVal_mono_free hm _ h1, fun e he => ⟨constAllowed_mono_free hm (h2 e he).1, (h2 e he).2⟩⟩
      have htyC : Allowed (engineWorld en) K P_proj AllowNat AllowStr (fun i => F i ∧ i < k) tyExpr :=
        Allowed.of_termAllowed (rawLeafIn_to_termAllowed hty cty)
      have hgv : GoodVal (engineWorld en) K P_proj AllowNat AllowStr (fun i => F i ∧ i < k) l.ty :=
        (derives_goodVal hCW ((Evidence.replays hev rfl) { Δ with locals := G.locals Δ.context } ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩) (F := fun i => F i ∧ i < k) hLoc).1 htyC (goodEnvFor_empty _ _ _ _ _ _ _)
      refine ⟨hgv, fun e he => Allowed.of_termAllowed (rawLeafIn_to_termAllowed (hval e he) (cval e he))⟩
  intro lid l hl hF
  obtain ⟨h1, h2⟩ := hk _ lid l hl rfl hF
  exact ⟨goodVal_mono_free (fun _ hi => hi.1) _ h1, fun e he => ⟨constAllowed_mono_free (fun _ (hi : F _ ∧ _ < _) => hi.1) (h2 e he).1, (h2 e he).2⟩⟩

private theorem checker_whnf_cone_of_hyp {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {e w : U32} {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (hu : Δ.unsafe_ = false)
    (hCH : ConeHyp (engineWorld ck.en) K AllowNat AllowStr)
    (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      ∀ F, (∀ i, F i → i < ck.en.locals.val.length) →
        LocalsScoped ck.en.t.scope ck.en.locals.val F →
        LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) F →
        RawScoped ck.en.t.scope e F →
        RawLeafIn ck.en.t.scope e (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) →
        TermAllowed (engineWorld ck'.en) K AllowNat AllowStr F w := by
  have mkArgs : ∀ {G1 : Ghost} (hq : QuotePost rows G Δ ck.en ck'.en G1) {F : Nat → Prop},
      (∀ i, F i → i < ck.en.locals.val.length) →
      LocalsScoped ck.en.t.scope ck.en.locals.val F →
      LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) F →
      RawScoped ck.en.t.scope e F →
      RawLeafIn ck.en.t.scope e (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) →
      LocalsScoped ck'.en.t.scope ck'.en.locals.val F ∧
      LocalsLeafIn ck'.en.t.scope ck'.en.locals.val (EvalLeaf (engineWorld ck'.en) K AllowNat AllowStr) F ∧
      TermAllowed (engineWorld ck'.en) K AllowNat AllowStr F e := by
    intro G1 hq F hF hLS hLC hRS hRC
    have hLS1 := hLS.grow hq.xN hq.locals hF
    have hLC1 : LocalsLeafIn ck'.en.t.scope ck'.en.locals.val (EvalLeaf (engineWorld ck'.en) K AllowNat AllowStr) F := by
      have h1 := hLC.grow hq.xN hq.locals hF
      intro k ty val hk hFk
      obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h1 k ty val hk hFk
      exact ⟨⟨rt, hrt, fun c hc => (evalLeaf_of_env_known_eq hq.env hq.known).mpr (hpt c hc)⟩, fun e0 he0 => by
        obtain ⟨re, hre, hpe⟩ := hv e0 he0
        exact ⟨re, hre, fun c hc => (evalLeaf_of_env_known_eq hq.env hq.known).mpr (hpe c hc)⟩⟩
    have hRS1 := hRS.mono hq.xN (fun _ hi => hi)
    have hRC1 : RawLeafIn ck'.en.t.scope e (EvalLeaf (engineWorld ck'.en) K AllowNat AllowStr) := by
      obtain ⟨re, hre, hpe⟩ := hRC.mono hq.xN
      exact ⟨re, hre, fun c hc => (evalLeaf_of_env_known_eq hq.env hq.known).mpr (hpe c hc)⟩
    exact ⟨hLS1, hLC1, rawLeafIn_to_termAllowed hRS1 hRC1⟩
  rcases hCH with hCW | hCE
  · obtain ⟨G1, hq, hck, hlt, hcone⟩ := checker_whnf_cone hinv ho he hu h
    refine ⟨G1, hq, hck, hlt, fun F hF hLS hLC hRS hRC => ?_⟩
    obtain ⟨hLS1, hLC1, hTAe⟩ := mkArgs hq hF hLS hLC hRS hRC
    have hCW1 := hCW.of_quotePost ho hq
    exact hcone (WorldExtends.refl _) (fun _ _ _ h => h) hCW1
      (localsAllowed_of_rawLeafIn hq.inv hCW1.toConeEvalWorld hLS1 hLC1) hTAe
  · obtain ⟨G1, hq, hck, hlt, hcone⟩ := checker_whnf_cone_eval hinv ho he hu h
    refine ⟨G1, hq, hck, hlt, fun F hF hLS hLC hRS hRC => ?_⟩
    obtain ⟨hLS1, hLC1, hTAe⟩ := mkArgs hq hF hLS hLC hRS hRC
    have hCE1 : ConeEvalWorld (engineWorld ck'.en) K (EvalAllowed (engineWorld ck'.en) K AllowNat) AllowNat AllowStr :=
      hCE.of_quotePost ho hq (fun c hc =>
        (evalAllowed_of_decl_known_eq (engineWorld_decl_eq_of_env hq.env) (by simp [engineWorld, hq.known])).mpr hc)
    exact hcone (WorldExtends.refl _) (fun _ _ _ h => h) hCE1
      (localsAllowed_of_rawLeafIn hq.inv hCE1 hLS1 hLC1) hTAe

/-! ### Cone preservation for `Checker::pi`, `binder_locals`, and `motive_infos` -/

/-- `Checker::pi` in a safe frame preserves `RawLeafIn (EvalLeaf W K AllowNat AllowStr)` alongside `RawScoped`. -/
private theorem checker_pi_cone {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {e w a b : U32} {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (hu : Δ.unsafe_ = false)
    (hCW : ConeHyp (engineWorld ck.en) K AllowNat AllowStr)
    (h : check.Checker.pi ck e = Result.ok (.Ok (w, a, b), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      termCell ck'.en.t.scope w.val = some (.Pi a b) ∧
      ∀ F, (∀ i, F i → i < ck.en.locals.val.length) →
        LocalsScoped ck.en.t.scope ck.en.locals.val F →
        LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) F →
        RawScoped ck.en.t.scope e F →
        RawLeafIn ck.en.t.scope e (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) →
        RawScoped ck'.en.t.scope w F ∧
        RawLeafIn ck'.en.t.scope w (EvalLeaf (engineWorld ck'.en) K AllowNat AllowStr) := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w0 =>
    obtain ⟨G1, hq, hck, hlt, hcone⟩ := checker_whnf_cone_of_hyp hinv ho he hu hCW hw
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    peel h as ⟨n, hn⟩
    cases n with
    | Pi a0 b0 =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨rawW, hrawW⟩ := hq.outer.store.terms.decodes _ hlt
      obtain ⟨node, hcell⟩ := rawTermDenotes_cell hrawW
      refine ⟨G1, hq, hck, (view_node_cell hq.outer.store.terms.store.packed hq.outer.store.terms.store.extra hn hcell) ▸ hcell, fun F hF hLS hLC hRS hRC => ?_⟩
      have hTAw := hcone F hF hLS hLC hRS hRC
      refine ⟨⟨rawW, hrawW, fun v hv => hTAw.2.1 v.val (cTermFrees_of_freeIn (fun _ => rfl) hrawW hv)⟩,
        rawLeafIn_of_termAllowed hrawW hTAw⟩
    | _ =>
      unwind h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- Upgrades `SafeAllowed` on a raw domain type checked by `checked_local_ok` to `K` directly
via its full-inference replay (`replays_full_infer_safe_rows`). -/
private theorem checked_local_constIn_K {rows : U32 → Option env.Decl} {K : U32 → Prop}
    {ck ck2 : check.Checker} {T : LocalTable} {Δ : Ctx} {a1 : U32} {ra1 : RawTerm} {τ : CVal}
    (htab1 : EnvRows ck.en.env rows) (htab2 : EnvRows ck2.en.env rows)
    (hu : Δ.unsafe_ = false) (hInf : Replays (engineWorld ck2.en) T Δ (.infer .full CEnv.empty a1 τ))
    (hra : RawTermDenotes (termCell ck2.en.t.scope) a1 ra1)
    (hSA : ∀ cn, ConstIn cn ra1 → SafeAllowed (engineWorld ck.en) K cn) :
    ∀ cn, ConstIn cn ra1 → K cn := fun cn hcn => by
  obtain ⟨d, hdR, hdU, hdP⟩ := replays_full_infer_safe_rows htab2 hu hInf
    (cTermNames_of_constIn (fun _ => rfl) hra hcn)
  exact hSA cn hcn ⟨declInfo d, by rw [engineWorld_decl_rows htab1, hdR]; rfl, ⟨hdU, hdP⟩⟩

/-- `inductive::binder_locals` loop preserves cone closure of opened parameter domains. -/
private theorem binder_locals_loop_cone {rows : U32 → Option env.Decl} {K : U32 → Prop} {AllowNat AllowStr : Prop} :
    ∀ (iter : core.ops.range.Range Usize) (c : check.Checker) (ty : U32) (locals : alloc.vec.Vec U32)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.binder_locals_loop iter c ty locals = Result.ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en →
        ty.val < termLen c.en.t.scope → Δ.unsafe_ = false →
        ConeHyp (engineWorld c.en) K AllowNat AllowStr → GadgetsInv c.en.t rows c.gadgets →
      ∀ qs, OpenedRun c.en.t.scope c.en.locals locals.val qs →
      ∀ F, (∀ i, F i → i < c.en.locals.val.length) →
        LocalsScoped c.en.t.scope c.en.locals.val F →
        LocalsLeafIn c.en.t.scope c.en.locals.val (EvalLeaf (engineWorld c.en) K AllowNat AllowStr) F →
        RawScoped c.en.t.scope ty F →
        RawLeafIn c.en.t.scope ty (EvalLeaf (engineWorld c.en) K AllowNat AllowStr) →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧
        OpenedRun ck'.en.t.scope ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', (∀ cn, LeafIn cn q.2 → EvalLeaf (engineWorld c.en) K AllowNat AllowStr cn) ∧
          ∀ cn, ConstIn cn q.2 → K cn) ∧
        LocalsScoped ck'.en.t.scope ck'.en.locals.val (addQs F qs') ∧
        LocalsLeafIn ck'.en.t.scope ck'.en.locals.val (EvalLeaf (engineWorld ck'.en) K AllowNat AllowStr) (addQs F qs') := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter c ty locals out h vs ck' hout G Δ hinv ho hty hu hCW hgI qs hopen F hF hLS hLC hRS hRC
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨G, [], QuotePost.refl hinv ho, by simpa using hopen, fun _ hq => (by cases hq),
      by rw [addQs_nil]; exact hLS, by rw [addQs_nil]; exact hLC⟩
  | some _ =>
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, hck, hcell, hpiC⟩ := checker_pi_cone hinv ho hty hu hCW hpi
      obtain ⟨hRSw, hRCw⟩ := hpiC F hF hLS hLC hRS hRC
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (termCell_some_lt hq1.outer.store.terms.store.packed hcell)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hgI1 : GadgetsInv ck.en.t rows ck.gadgets := hgI.of_eq (by rw [hck]) hq1.xN hq1.xL
      obtain ⟨g, rfl, -, hgg, hunr⟩ := unannotated_gadgets hq1.outer.env.table hq1.outer.store.terms.store hgI1 hun
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, τ, hInf⟩ :=
          checked_local_ok (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        obtain ⟨locals1, hpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hq3, hr3⟩ := subst_post hq2'.inv hq2'.outer (by rw [hloc2']; simp)
          (hrb.mono hx2.cells) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2.cells⟩
        have hrun1 : OpenedRun t.scope ck2.en.locals locals1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hopen.1 _ hp
          have := hv.lt_len; have := hq1.locals_le; rw [hxlen']; omega
        have hpiF := hRSw.of_raw hrbd
        have hpiC := hRCw.of_raw hrbd
        have hra1F : ∀ i, FreeIn i ra1 → F i.val := fun i hi => hpiF i (.inl (freeIn_unannotates hUn hi))
        have hra1C : ∀ cn, LeafIn cn ra1 → EvalLeaf (engineWorld ck.en) K AllowNat AllowStr cn :=
          fun cn hcn => hpiC cn (.inl (leafIn_unannotates hUn hcn))
        have hFx : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (hF i hi) hq1.locals_le
        have hF2 : ∀ i, (F i ∨ i = x.val) → i < ck2.en.locals.val.length := fun i hi => by
          rw [hloc2']; rcases hi with hi | rfl
          · have := hFx i hi; simp; omega
          · rw [hxlen']; simp
        have hLS2 : LocalsScoped ck2.en.t.scope ck2.en.locals.val (fun i => F i ∨ i = x.val) := by
          have hp := (hLS.grow hq1.xN hq1.locals hF).push hFx ⟨ra1, hra1, hra1F⟩
          rw [← hxlen', ← hloc2'] at hp
          exact hp.grow hx2 ⟨[], by simp⟩ hF2
        have hLC2 : LocalsLeafIn ck2.en.t.scope ck2.en.locals.val (EvalLeaf (engineWorld ck2.en) K AllowNat AllowStr) (fun i => F i ∨ i = x.val) := by
          have hLC1 : LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) F := by
            have h1 := hLC.grow hq1.xN hq1.locals hF
            intro k ty0 val0 hk hFk
            obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h1 k ty0 val0 hk hFk
            exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
              obtain ⟨re, hre, hpe⟩ := hv e0 he0
              exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpe cn hcn)⟩⟩
          have hp := hLC1.push hFx ⟨ra1, hra1, hra1C⟩
          rw [← hxlen', ← hloc2'] at hp
          have hp2 := hp.grow (L' := ck2.en.locals.val) hx2 ⟨[], by simp⟩ hF2
          intro k ty0 val0 hk hFk
          obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := hp2 k ty0 val0 hk hFk
          exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq2'.env hq2'.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
            obtain ⟨re, hre, hpe⟩ := hv e0 he0
            exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq2'.env hq2'.known).mpr (hpe cn hcn)⟩⟩
        have hRS3 : RawScoped t.scope ty1 (fun i => F i ∨ i = x.val) := ⟨_, hr3, fun i hi => by
          rcases freeIn_substBlock hi with h0 | ⟨a0, ha0, h0⟩
          · exact .inl (hpiF i (.inr h0))
          · simp only [List.mem_singleton] at ha0; subst ha0; simp only [FreeIn] at h0; exact .inr (by rw [h0])⟩
        have hRC3 : RawLeafIn t.scope ty1 (EvalLeaf (engineWorld { ck2.en with t }) K AllowNat AllowStr) := ⟨_, hr3, fun cn hcn => by
          rcases leafIn_substBlock hcn with h0 | ⟨a0, ha0, h0⟩
          · exact (evalLeaf_of_env_known_eq hq13.env hq13.known).mpr ((evalLeaf_of_env_known_eq hq1.env hq1.known).mp (hpiC cn (.inr h0)))
          · simp only [List.mem_singleton] at ha0; subst ha0; cases h0⟩
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        have hq23 := hq2'.trans hq3
        have hCW3 := hCW.of_quotePost ho hq13
        obtain ⟨G', qs', hqR, hrunR, hqs'C, hLS', hLC'⟩ := ih _ _ _ _ _ h vs ck' rfl G2 Δ
          hq3.inv hq3.outer (termCell_some_lt hq3.outer.store.terms.store.packed hn1) hu hCW3
          (hgg.of_eq hg2 hq23.xN hq23.xL) _ hrun1 (fun i => F i ∨ i = x.val) hF2
          (hLS2.grow hq3.xN hq3.locals hF2)
          (by
            have h3 := hLC2.grow hq3.xN hq3.locals hF2
            intro k ty0 val0 hk hFk
            obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h3 k ty0 val0 hk hFk
            exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq3.env hq3.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
              obtain ⟨re, hre, hpe⟩ := hv e0 he0
              exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq3.env hq3.known).mpr (hpe cn hcn)⟩⟩)
          hRS3 hRC3
        have hra1K := checked_local_constIn_K hq1.outer.env.table hq2'.outer.env.table hu hInf
          (hra1.mono hx2.cells) (fun cn hcn => (hra1C (.const cn) (leafIn_const_iff.mpr hcn)).1)
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, by simpa using hrunR, fun q hq => ?_,
          by rw [← addQs_cons_eq]; exact hLS', by rw [← addQs_cons_eq]; exact hLC'⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mp (hra1C cn hcn), hra1K⟩
        · exact ⟨fun cn hcn => (evalLeaf_of_env_known_eq hq13.env hq13.known).mp ((hqs'C q hq).1 cn hcn), (hqs'C q hq).2⟩

/-- `inductive::instantiate_pis` loop preserves `RawLeafIn (SafeAllowed W K)` alongside `RawScoped`. -/
private theorem instantiate_pis_loop_cone {rows : U32 → Option env.Decl} {K : U32 → Prop} {AllowNat AllowStr : Prop} :
    ∀ (iter : core.slice.iter.Iter U32) (c : check.Checker) (ty : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.instantiate_pis_loop iter c ty = Result.ok out →
      ∀ ty' ck', out = (.Ok ty', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en →
        ty.val < termLen c.en.t.scope → Δ.unsafe_ = false →
        ConeHyp (engineWorld c.en) K AllowNat AllowStr →
      ∀ ps, List.Forall₂ (VarOK c.en.t.scope c.en.locals) (sliceRest iter) ps →
      ∀ F, (∀ i, F i → i < c.en.locals.val.length) →
        LocalsScoped c.en.t.scope c.en.locals.val F →
        LocalsLeafIn c.en.t.scope c.en.locals.val (EvalLeaf (engineWorld c.en) K AllowNat AllowStr) F →
        RawScoped c.en.t.scope ty F →
        RawLeafIn c.en.t.scope ty (EvalLeaf (engineWorld c.en) K AllowNat AllowStr) →
        (∀ q ∈ ps, F q.1.val) →
      ∃ G', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.gadgets = c.gadgets ∧
        ty'.val < termLen ck'.en.t.scope ∧
        RawScoped ck'.en.t.scope ty' F ∧
        RawLeafIn ck'.en.t.scope ty' (EvalLeaf (engineWorld ck'.en) K AllowNat AllowStr) := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter c ty out h ty' ck' hout G Δ hinv ho hty hu hCW ps hps F hF hLS hLC hRS hRC hpsF
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨G, QuotePost.refl hinv ho, rfl, hty, hRS, hRC⟩
  | some p =>
    have hcons : sliceRest iter = p :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons y ys => rw [hr] at ho1 hrest; simp at ho1 hrest; rw [ho1, hrest]
    rw [hcons] at hps
    obtain ⟨q, ps', hq, hps', rfl⟩ : ∃ q ps', VarOK c.en.t.scope c.en.locals p q ∧
        List.Forall₂ (VarOK c.en.t.scope c.en.locals) (sliceRest iter1) ps' ∧ ps = q :: ps' := by
      cases hps with
      | cons hq hps' => exact ⟨_, _, hq, hps', rfl⟩
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, hck, hcell, hpiC⟩ := checker_pi_cone hinv ho hty hu hCW hpi
      obtain ⟨hRSw, hRCw⟩ := hpiC F hF hLS hLC hRS hRC
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (termCell_some_lt hq1.outer.store.terms.store.packed hcell)
      obtain ⟨ra, rb, rfl, -, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hne1 : ck.en.locals.val ≠ [] := by
        intro hnil
        have hlt := hq.lt_len
        have hle := hq1.locals_le
        rw [hnil, List.length_nil] at hle
        omega
      obtain ⟨_, _, hcellp, _, _⟩ := hq
      obtain ⟨hq2, hr2⟩ := subst_post hq1.inv hq1.outer hne1 hrb (.free (hq1.xN.cells _ _ hcellp)) hsub
      have hq12 := hq1.trans hq2
      have hCW2 := hCW.of_quotePost ho hq12
      have hpiF := hRSw.of_raw hrbd
      have hpiC := hRCw.of_raw hrbd
      have hRS2 : RawScoped t.scope ty1 F := ⟨_, hr2, fun i hi => by
        rcases freeIn_substBlock hi with h0 | ⟨a0, ha0, h0⟩
        · exact hpiF i (.inr h0)
        · simp only [List.mem_singleton] at ha0; subst ha0
          simp only [FreeIn] at h0; rw [← h0]; exact hpsF q List.mem_cons_self⟩
      have hRC2 : RawLeafIn t.scope ty1 (EvalLeaf (engineWorld { ck.en with t }) K AllowNat AllowStr) := ⟨_, hr2, fun cn hcn => by
        rcases leafIn_substBlock hcn with h0 | ⟨a0, ha0, h0⟩
        · exact (evalLeaf_of_env_known_eq hq12.env hq12.known).mpr ((evalLeaf_of_env_known_eq hq1.env hq1.known).mp (hpiC cn (.inr h0)))
        · simp only [List.mem_singleton] at ha0; subst ha0; cases h0⟩
      obtain ⟨n1, hn1⟩ := rtd_cell hr2
      have hF2 : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (hF i hi) hq1.locals_le
      obtain ⟨G', hqR, hgR, hltR, hRSR, hRCR⟩ := ih _ _ _ _ h ty' ck' rfl G1 Δ hq2.inv hq2.outer
        (termCell_some_lt hq2.outer.store.terms.store.packed hn1) hu hCW2 ps'
        (hps'.imp fun _ _ hv => hv.grow hq12.xN hq12.locals) F hF2
        (hLS.grow hq12.xN hq12.locals hF)
        (by
          have h12 := hLC.grow hq12.xN hq12.locals hF
          intro k ty0 val0 hk hFk
          obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h12 k ty0 val0 hk hFk
          exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq12.env hq12.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
            obtain ⟨re, hre, hpe⟩ := hv e0 he0
            exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq12.env hq12.known).mpr (hpe cn hcn)⟩⟩)
        hRS2 hRC2 (fun q' hq' => hpsF q' (List.mem_cons_of_mem _ hq'))
      exact ⟨G', hq12.trans hqR, by rw [hgR, hck], hltR, hRSR, hRCR⟩

/-- `inductive::index_locals` loop preserves cone closure of opened index binder domains. -/
private theorem index_locals_loop_cone {rows : U32 → Option env.Decl} {K : U32 → Prop} {AllowNat AllowStr : Prop} :
    ∀ (c : check.Checker) (ty : U32) (indices : alloc.vec.Vec U32) (e : env.Environment)
      (c1 : synthetic.Context)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.index_locals_loop c ty indices e c1 = Result.ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en →
        ty.val < termLen c.en.t.scope → Δ.unsafe_ = false →
        ConeHyp (engineWorld c.en) K AllowNat AllowStr → GadgetsInv c.en.t rows c.gadgets →
      ∀ qs, OpenedRun c.en.t.scope c.en.locals indices.val qs →
      ∀ F, (∀ i, F i → i < c.en.locals.val.length) →
        LocalsScoped c.en.t.scope c.en.locals.val F →
        LocalsLeafIn c.en.t.scope c.en.locals.val (EvalLeaf (engineWorld c.en) K AllowNat AllowStr) F →
        RawScoped c.en.t.scope ty F →
        RawLeafIn c.en.t.scope ty (EvalLeaf (engineWorld c.en) K AllowNat AllowStr) →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧
        GadgetsInv ck'.en.t rows ck'.gadgets ∧
        OpenedRun ck'.en.t.scope ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', (∀ cn, LeafIn cn q.2 → EvalLeaf (engineWorld c.en) K AllowNat AllowStr cn) ∧
          ∀ cn, ConstIn cn q.2 → K cn) := by
  partial_induct inductive.index_locals_loop
  intro loop ih c ty indices e c1 out h vs ck' hout G Δ hinv ho hty hu hCW hgI qs hopen F hF hLS hLC hRS hRC
  subst hout
  obtain ⟨⟨r, ck⟩, hw, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective hs
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w =>
    obtain ⟨G1, hq1, hck, hltw, hcone⟩ := checker_whnf_cone_of_hyp hinv ho hty hu hCW hw
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hs
    obtain ⟨nv, hview, hs⟩ := bind_eq_ok hs
    obtain ⟨rawW, hrawW⟩ := hq1.outer.store.terms.decodes _ hltw
    obtain ⟨nd, hcell0⟩ := rawTermDenotes_cell hrawW
    have hnv := view_node_cell hq1.outer.store.terms.store.packed hq1.outer.store.terms.store.extra hview hcell0
    cases nv with
    | Pi a b =>
      subst nd
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell0 hrawW
      have hTAw := hcone F hF hLS hLC hRS hRC
      have hpiF : ∀ i, FreeIn i (.pi ra rb) → F i.val := fun i hi => hTAw.2.1 i.val (cTermFrees_of_freeIn (fun _ => rfl) hrawW hi)
      have hpiC : ∀ cn, LeafIn cn (.pi ra rb) → EvalLeaf (engineWorld ck.en) K AllowNat AllowStr cn :=
        (rawLeafIn_of_termAllowed hrawW hTAw).of_raw hrawW
      obtain ⟨⟨a1, ckU⟩, hun, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      have hgI1 : GadgetsInv ck.en.t rows ck.gadgets := hgI.of_eq (by rw [hck]) hq1.xN hq1.xL
      obtain ⟨g, rfl, -, hgg, hunr⟩ := unannotated_gadgets hq1.outer.env.table hq1.outer.store.terms.store hgI1 hun
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, τ, hInf⟩ :=
          checked_local_ok (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        obtain ⟨indices1, hpush, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨ty1, t⟩, hsub, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
        obtain ⟨hq3, hr3⟩ := subst_post hq2'.inv hq2'.outer (by rw [hloc2']; simp)
          (hrb.mono hx2.cells) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2.cells⟩
        have hrun1 : OpenedRun t.scope ck2.en.locals indices1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hopen.1 _ hp
          have := hv.lt_len; have := hq1.locals_le; rw [hxlen']; omega
        have hra1F : ∀ i, FreeIn i ra1 → F i.val := fun i hi => hpiF i (.inl (freeIn_unannotates hUn hi))
        have hra1C : ∀ cn, LeafIn cn ra1 → EvalLeaf (engineWorld ck.en) K AllowNat AllowStr cn :=
          fun cn hcn => hpiC cn (.inl (leafIn_unannotates hUn hcn))
        have hFx : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (hF i hi) hq1.locals_le
        have hF2 : ∀ i, (F i ∨ i = x.val) → i < ck2.en.locals.val.length := fun i hi => by
          rw [hloc2']; rcases hi with hi | rfl
          · have := hFx i hi; simp; omega
          · rw [hxlen']; simp
        have hLS1 := hLS.grow hq1.xN hq1.locals hF
        have hLC1 : LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) F := by
          have h1 := hLC.grow hq1.xN hq1.locals hF
          intro k ty0 val0 hk hFk
          obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h1 k ty0 val0 hk hFk
          exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
            obtain ⟨re, hre, hpe⟩ := hv e0 he0
            exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpe cn hcn)⟩⟩
        have hLS2 : LocalsScoped ck2.en.t.scope ck2.en.locals.val (fun i => F i ∨ i = x.val) := by
          have hp := hLS1.push hFx ⟨ra1, hra1, hra1F⟩
          rw [← hxlen', ← hloc2'] at hp
          exact hp.grow hx2 ⟨[], by simp⟩ hF2
        have hLC2 : LocalsLeafIn ck2.en.t.scope ck2.en.locals.val (EvalLeaf (engineWorld ck2.en) K AllowNat AllowStr) (fun i => F i ∨ i = x.val) := by
          have hp := hLC1.push hFx ⟨ra1, hra1, hra1C⟩
          rw [← hxlen', ← hloc2'] at hp
          have hp2 := hp.grow (L' := ck2.en.locals.val) hx2 ⟨[], by simp⟩ hF2
          intro k ty0 val0 hk hFk
          obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := hp2 k ty0 val0 hk hFk
          exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq2'.env hq2'.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
            obtain ⟨re, hre, hpe⟩ := hv e0 he0
            exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq2'.env hq2'.known).mpr (hpe cn hcn)⟩⟩
        have hRS3 : RawScoped t.scope ty1 (fun i => F i ∨ i = x.val) := ⟨_, hr3, fun i hi => by
          rcases freeIn_substBlock hi with h0 | ⟨a0, ha0, h0⟩
          · exact .inl (hpiF i (.inr h0))
          · simp only [List.mem_singleton] at ha0; subst ha0; simp only [FreeIn] at h0; exact .inr (by rw [h0])⟩
        have hRC3 : RawLeafIn t.scope ty1 (EvalLeaf (engineWorld { ck2.en with t }) K AllowNat AllowStr) := ⟨_, hr3, fun cn hcn => by
          rcases leafIn_substBlock hcn with h0 | ⟨a0, ha0, h0⟩
          · exact (evalLeaf_of_env_known_eq hq13.env hq13.known).mpr ((evalLeaf_of_env_known_eq hq1.env hq1.known).mp (hpiC cn (.inr h0)))
          · simp only [List.mem_singleton] at ha0; subst ha0; cases h0⟩
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        have hq23 := hq2'.trans hq3
        have hCW3 := hCW.of_quotePost ho hq13
        obtain ⟨G', qs', hqR, hgR, hrunR, hqs'C⟩ := ih _ _ _ _ _ _ h vs ck' rfl G2 Δ
          hq3.inv hq3.outer (termCell_some_lt hq3.outer.store.terms.store.packed hn1) hu hCW3
          (hgg.of_eq hg2 hq23.xN hq23.xL) _ hrun1 (fun i => F i ∨ i = x.val) hF2
          (hLS2.grow hq3.xN hq3.locals hF2)
          (by
            have h3 := hLC2.grow hq3.xN hq3.locals hF2
            intro k ty0 val0 hk hFk
            obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h3 k ty0 val0 hk hFk
            exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq3.env hq3.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
              obtain ⟨re, hre, hpe⟩ := hv e0 he0
              exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq3.env hq3.known).mpr (hpe cn hcn)⟩⟩)
          hRS3 hRC3
        have hra1K := checked_local_constIn_K hq1.outer.env.table hq2'.outer.env.table hu hInf
          (hra1.mono hx2.cells) (fun cn hcn => (hra1C (.const cn) (leafIn_const_iff.mpr hcn)).1)
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, hgR, by simpa using hrunR, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mp (hra1C cn hcn), hra1K⟩
        · exact ⟨fun cn hcn => (evalLeaf_of_env_known_eq hq13.env hq13.known).mp ((hqs'C q hq).1 cn hcn), (hqs'C q hq).2⟩
    | _ =>
      cases Result.ok_injective hs
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨G1, [], hq1, hgI.of_eq (by rw [hck]) hq1.xN hq1.xL, by simpa using hopen.grow hq1.xN hq1.locals, fun _ hq => (by cases hq)⟩

/-- `inductive::motive_info` yields cone-closed index binder domains alongside `motive_info_ok`. -/
private theorem motive_info_cone {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {i : inductive.Ind} {params levels : Slice U32} {elim : U32}
    {info : inductive.Info} {pqs : List (U32 × RawTerm)} {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (h : inductive.motive_info ck i params levels elim = Result.ok (.Ok info, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hty : i.d.ty.val < termLen ck.en.t.scope) (hu : Δ.unsafe_ = false)
    (hCW : ConeHyp (engineWorld ck.en) K AllowNat AllowStr)
    (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    (hL : LocalsScoped ck.en.t.scope ck.en.locals.val (addQs (fun _ => False) pqs))
    (hLC : LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) (addQs (fun _ => False) pqs))
    (hcl : RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hRC : RawLeafIn ck.en.t.scope i.d.ty (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr))
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ (G' : Ghost) (qsI : List (U32 × RawTerm)),
      QuotePost rows G Δ ck.en ck'.en G' ∧
      GadgetsInv ck'.en.t rows ck'.gadgets ∧
      OpenedRun ck'.en.t.scope ck'.en.locals info.indices.val qsI ∧
      (∀ q ∈ qsI, (∀ cn, LeafIn cn q.2 → EvalLeaf (engineWorld ck.en) K AllowNat AllowStr cn) ∧
        ∀ cn, ConstIn cn q.2 → K cn) := by
  have hPlt : ∀ j, addQs (fun _ => False) pqs j → j < ck.en.locals.val.length := fun j hj => by
    obtain ⟨q, hq, rfl⟩ := hj.resolve_left id
    obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hps _ hq
    exact hv.lt_len
  unfold inductive.motive_info at h
  obtain ⟨⟨r, ck1⟩, hip, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    unfold inductive.instantiate_pis SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hip
    obtain ⟨iter, hiter, hip⟩ := bind_eq_ok hip
    cases Result.ok_injective hiter
    obtain ⟨G1, hq1, hg1, hval, hRS1, hRC1⟩ := instantiate_pis_loop_cone _ _ _ _ hip _ _ rfl G Δ hinv ho hty hu hCW pqs
      (by simp only [sliceRest, List.drop_zero]; exact hps) (addQs (fun _ => False) pqs) hPlt hL hLC
      (hcl.mono (TermArenasExtend.refl _) fun _ h0 => h0.elim) hRC (fun q hq => .inr ⟨q, hq, rfl⟩)
    obtain ⟨⟨r1, ck2⟩, hil, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val1 =>
      unfold inductive.index_locals at hil
      have hCW1 := hCW.of_quotePost ho hq1
      obtain ⟨G2, qsI, hq2, hgI2, hrunI, hqsIC⟩ := index_locals_loop_cone _ _ _ _ _ _ hil _ _ rfl G1 Δ
        hq1.inv hq1.outer hval hu hCW1 (hgI.of_eq hg1 hq1.xN hq1.xL) ([] : List _) ⟨.nil, .nil⟩
        (addQs (fun _ => False) pqs) (fun j hj => lt_of_lt_of_le (hPlt j hj) hq1.locals_le)
        (hL.grow hq1.xN hq1.locals hPlt)
        (by
          have h1 := hLC.grow hq1.xN hq1.locals hPlt
          intro k ty0 val0 hk hFk
          obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h1 k ty0 val0 hk hFk
          exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
            obtain ⟨re, hre, hpe⟩ := hv e0 he0
            exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpe cn hcn)⟩⟩)
        hRS1 hRC1
      simp only [List.nil_append] at hrunI
      simp only at h
      split at h
      · unwind h; cases (Prod.mk.inj (Result.ok_injective h)).1
      obtain ⟨⟨cf, t⟩, hcf, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨it, t1⟩, hit, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨it1, t2⟩, hit1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨r2, ck3⟩, hcl3, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r2 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok major =>
        obtain ⟨⟨s, t3⟩, hs3, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, ck4⟩, hb1, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨m2, ck5⟩, hb2, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨r3, ck6⟩, hcl6, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases r3 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok motive =>
          have h' := Result.ok_injective h
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          have hq12 := hq1.trans hq2
          have hpsK : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals) params.val pqs :=
            hps.imp (fun _ _ hv => hv.grow hq12.xN hq12.locals)
          obtain ⟨hqC, hrC⟩ := constant_post hq2.inv hq2.outer hcf
          have hpsC : List.Forall₂ (VarOK t.scope ck2.en.locals) params.val pqs :=
            hpsK.imp (fun _ _ hv => hv.grow hqC.xN ⟨[], by simp⟩)
          have hnonP : params.val ≠ [] → ck2.en.locals.val ≠ [] := fun hne hnil => by
            obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
            obtain ⟨q, _, hq⟩ := List.Forall₂.mem_left hpsK (by rw [hp]; exact List.mem_cons_self)
            have := hq.lt_len; rw [hnil] at this; simp at this
          obtain ⟨hqA1, hrA1⟩ := apps_post (en := { ck2.en with t := t }) hqC.inv hqC.outer
            hnonP hrC (varOK_args hpsC) hit
          have hrunI1 : OpenedRun t1.scope ck2.en.locals val1.val qsI :=
            hrunI.grow (hqC.xN.trans hqA1.xN) ⟨[], by simp⟩
          have hnonI : (alloc.vec.Vec.deref val1).val ≠ [] → ck2.en.locals.val ≠ [] := fun hne hnil => by
            have hne' : val1.val ≠ [] := by simpa [alloc.vec.Vec.deref] using hne
            obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne'
            obtain ⟨q, _, hq⟩ := List.Forall₂.mem_left hrunI1.1 (by rw [hp]; exact List.mem_cons_self)
            have := hq.lt_len; rw [hnil] at this; simp at this
          obtain ⟨hqA2, hrA2⟩ := apps_post (en := { ck2.en with t := t1 }) hqA1.inv hqA1.outer hnonI hrA1
            (ras := qsI.map fun q => RawTerm.free q.1)
            (by rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref]]; exact varOK_args hrunI1.1)
            hit1
          obtain ⟨xM, hxM, hlocM, -, hxM3, -, hcellM, -, -, -, hgM3, G3, hq3, -⟩ :=
            checked_local_ok (ck := { ck2 with en := { ck2.en with t := t2 } }) hqA2.inv hqA2.outer hcl3
          have hq3' : QuotePost rows G2 Δ { ck2.en with t := t2 } ck3.en G3 := hq3
          have hlocM' : ck3.en.locals.val = ck2.en.locals.val ++ [(it1, none)] := hlocM
          have hxM' : xM.val = ck2.en.locals.val.length := hxM
          obtain ⟨hiN, hoN, hXN, hxNN, hxLN, hrS⟩ :=
            hq3'.inv.node_step hq3'.outer (n := .«Sort» elim) (r := .sort elim) rfl hs3
          have hqN := QuotePost.of_terms hiN hoN hxNN hxLN hXN
          have hs1v : s1.val = [major] := by
            simp only [lift] at hs1; cases Result.ok_injective hs1; rfl
          have hlocM_ne : ck3.en.locals.val ≠ [] := by rw [hlocM']; simp
          have hlocxM : ck3.en.locals.val[xM.val]? = some (it1, none) := by rw [hlocM', hxM']; simp
          obtain ⟨hqB1, hrB1⟩ := checker_bind_post (ck := { ck3 with en := { ck3.en with t := t3 } }) hqN.inv
            hqN.outer hlocM_ne
            (xs := [(xM, majorRaw i.d.name levels.val pqs qsI)]) (by
              rw [hs1v]
              exact .cons ⟨it1, none, hxNN.cells _ _ hcellM, hlocxM, (hrA2.mono hxM3.cells).mono hxNN.cells⟩ .nil)
            (by rw [hs1v]; simp) hrS hb1
          have hq3B := (hq3'.trans hqN).trans hqB1
          have hrunI4 : OpenedRun ck4.en.t.scope ck4.en.locals val1.val qsI :=
            hrunI1.grow ((hqA2.xN.trans hxM3).trans (hqN.xN.trans hqB1.xN)) hq3B.locals
          have hsmallI : (alloc.vec.Vec.deref val1).val.length < 2 ^ 32 := by
            rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref], hrunI.1.length_eq]
            have hpw : (qsI.map fun q : U32 × RawTerm => q.1.val).Pairwise (· < ·) := List.pairwise_map.mpr hrunI.2
            have hb := pairwise_lt_length_le (N := xM.val) hpw (fun n hn => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
              obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hrunI.1 _ hq
              rw [hxM']; exact hv.lt_len)
            simp only [List.length_map] at hb
            exact Nat.lt_of_le_of_lt hb xM.hBounds
          obtain ⟨hqB2, -⟩ := checker_bind_post hqB1.inv hqB1.outer
            (by obtain ⟨ad, had⟩ := (hqN.trans hqB1).locals; rw [had]; simp [hlocM_ne])
            (by rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref]]; exact hrunI4.1)
            hsmallI hrB1 hb2
          obtain ⟨-, -, -, -, -, -, -, -, -, -, hg6, G6, hq6, -⟩ := checked_local_ok hqB2.inv hqB2.outer hcl6
          have hq26 := (hqC.trans (hqA1.trans hqA2)).trans ((hq3B.trans hqB2).trans hq6)
          have hg26 : ck6.gadgets = ck2.gadgets := by
            rw [hg6, checker_bind_gadgets hb2, checker_bind_gadgets hb1, hgM3]
          refine ⟨G6, qsI, hq12.trans hq26, hgI2.of_eq hg26 hq26.xN hq26.xL, hrunI.grow hq26.xN hq26.locals,
            fun q hq => ⟨fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mp ((hqsIC q hq).1 cn hcn), (hqsIC q hq).2⟩⟩

/-- `inductive::motive_infos` loop yields cone-closed index binder domains for every family. -/
private theorem motive_infos_loop_cone {rows : U32 → Option env.Decl} {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (params levels : Slice U32) (elim : U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ind) (ck : check.Checker) (infos : alloc.vec.Vec inductive.Info)
      (out : (core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.motive_infos_loop params levels iter ck elim infos = Result.ok out →
      ∀ infos' ck', out = (.Ok infos', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        (∀ i ∈ sliceRest iter, i.d.ty.val < termLen ck.en.t.scope) → Δ.unsafe_ = false →
        ConeHyp (engineWorld ck.en) K AllowNat AllowStr →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs →
      LocalsScoped ck.en.t.scope ck.en.locals.val (addQs (fun _ => False) pqs) →
      LocalsLeafIn ck.en.t.scope ck.en.locals.val (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr) (addQs (fun _ => False) pqs) →
      (∀ i ∈ sliceRest iter, RawScoped ck.en.t.scope i.d.ty (fun _ => False)) →
      (∀ i ∈ sliceRest iter, RawLeafIn ck.en.t.scope i.d.ty (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr)) →
      GadgetsInv ck.en.t rows ck.gadgets →
      ∃ G' rest, QuotePost rows G Δ ck.en ck'.en G' ∧
        infos'.val = infos.val ++ rest ∧
        ∀ info ∈ rest, ∃ qsI, OpenedRun ck'.en.t.scope ck'.en.locals info.indices.val qsI ∧
          ∀ q ∈ qsI, (∀ cn, LeafIn cn q.2 → EvalLeaf (engineWorld ck.en) K AllowNat AllowStr cn) ∧
            ∀ cn, ConstIn cn q.2 → K cn := by
  partial_induct inductive.motive_infos_loop
  intro loop ih iter ck infos out h infos' ck' hout G Δ hinv ho htys hu hCW pqs hps hLS hLC hRS hRC hgI
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨G, [], QuotePost.refl hinv ho, by simp, fun _ hi => (by cases hi)⟩
  | some i =>
    have hcons : sliceRest iter = i :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons y ys => rw [hr] at ho1 hrest; simp at ho1 hrest; rw [ho1, hrest]
    obtain ⟨⟨r, ck1⟩, hmi, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok info =>
      have hiMem : i ∈ sliceRest iter := by rw [hcons]; exact List.mem_cons_self
      obtain ⟨G1, qsI, hq1, hgI1, hrunI, hqsIC⟩ := motive_info_cone hmi hinv ho (htys i hiMem) hu hCW hps hLS hLC
        (hRS i hiMem) (hRC i hiMem) hgI
      obtain ⟨infos1, hpush, h⟩ := bind_eq_ok h
      have hPlt : ∀ j, addQs (fun _ => False) pqs j → j < ck.en.locals.val.length := fun j hj => by
        obtain ⟨q, hq, rfl⟩ := hj.resolve_left id
        obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hps _ hq
        exact hv.lt_len
      have hCW1 := hCW.of_quotePost ho hq1
      obtain ⟨G', rest, hqR, hinfR, hRestC⟩ := ih _ _ _ _ h infos' ck' rfl G1 Δ hq1.inv hq1.outer
        (fun i' hi' => hq1.lt ho (htys i' (by rw [hcons]; exact List.mem_cons_of_mem _ hi')))
        hu hCW1 pqs (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
        (hLS.grow hq1.xN hq1.locals hPlt)
        (by
          have h1 := hLC.grow hq1.xN hq1.locals hPlt
          intro k ty0 val0 hk hFk
          obtain ⟨⟨rt, hrt, hpt⟩, hv⟩ := h1 k ty0 val0 hk hFk
          exact ⟨⟨rt, hrt, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpt cn hcn)⟩, fun e0 he0 => by
            obtain ⟨re, hre, hpe⟩ := hv e0 he0
            exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpe cn hcn)⟩⟩)
        (fun i' hi' => (hRS i' (by rw [hcons]; exact List.mem_cons_of_mem _ hi')).mono hq1.xN fun _ h0 => h0)
        (fun i' hi' => by
          obtain ⟨re, hre, hpe⟩ := (hRC i' (by rw [hcons]; exact List.mem_cons_of_mem _ hi')).mono hq1.xN
          exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mpr (hpe cn hcn)⟩)
        hgI1
      refine ⟨G', info :: rest, hq1.trans hqR, by rw [hinfR, Layered.Nbe.vec_push hpush]; simp, fun inf hinf => ?_⟩
      rcases List.mem_cons.mp hinf with rfl | hinf
      · exact ⟨qsI, hrunI.grow hqR.xN hqR.locals, hqsIC⟩
      · obtain ⟨qs', hrun', hc'⟩ := hRestC inf hinf
        exact ⟨qs', hrun', fun q hq => ⟨fun cn hcn => (evalLeaf_of_env_known_eq hq1.env hq1.known).mp ((hc' q hq).1 cn hcn), (hc' q hq).2⟩⟩

/-! ### Top-level cone closure theorem for `recursor_declarations` -/

private theorem recursor_declarations_cone_finish
    {self : inductive.Recursors} {inds : List inductive.Ind} {ctors : List inductive.Ctor}
    {shapes : List (alloc.vec.Vec (Option (U32 × Usize)))}
    {levels : Slice U32} {elim : U32} {nInds : Usize} {k : Bool} {i0 : inductive.Ind}
    {ck2 ck3 ck4 : check.Checker} {G2 : Ghost} {Δ : Ctx}
    {pqs : List (U32 × RawTerm)} {infos : List inductive.Info}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    {minors : List U32} {ctor_args : List CtorArgsT} {opens : List (List (U32 × RawTerm))}
    {Mq : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {decls : List env.Decl} {P : ConeLeaf → Prop}
    (hlenP : pqs.length = i0.params.val)
    (hlen : ctors.length = shapes.length)
    (hcr : List.Forall₂ (CtorRaw ck2.en.t.scope) (ctors.zip shapes) crs)
    (hIs : List.Forall₂ (InfoIn ck2.en.t.scope ck2.en.locals) infos Is)
    (hcertsM : List.Forall₂ (fun i info => ∃ n0,
      MotiveCert (engineWorld ck2.en) G2.locals Δ ck2.en ck2.gadgets n0 pqs levels elim i info) inds infos)
    (hRestConst : ∀ info ∈ infos, ∃ qsI, OpenedRun ck2.en.t.scope ck2.en.locals info.indices.val qsI ∧
      ∀ q ∈ qsI, ∀ cn, LeafIn cn q.2 → P cn)
    (hcertsMin : List.Forall₂ (fun cr x => MinorCert ck3.en.t.scope ck3.en.locals ck3.gadgets
      ck2.en.locals.val.length pqs.length inds levels.val pqs (Is.map (·.2.2)) cr x.1 x.2.1 x.2.2)
      crs (minors.zip (ctor_args.zip opens)))
    (hMq : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) minors Mq)
    (hR : List.Forall₂ (RuleIn self ck3.en.t.scope ck3.en.locals) (ctors.zip ctor_args) Rs)
    (hlMA : minors.length = ctor_args.length)
    (hlo : ctor_args.length = opens.length)
    (hdecls : List.Forall₂ (DeclOut self inds ck4.en.t.scope pqs (Is.map (·.2.2)) Mq
      (pqs.map fun q => RawTerm.free q.1) ((Is.map (·.2.2)).map fun q => RawTerm.free q.1)
      (Mq.map fun q => RawTerm.free q.1) Rs Is i0.params nInds k)
      decls (inds.zipIdx 0))
    (hPqsP : ∀ q ∈ pqs, ∀ c, LeafIn c q.2 → P c)
    (hIndName : ∀ i ∈ inds, P (.const i.d.name))
    (hCtorConst : ∀ cr ∈ crs, ∀ c, LeafIn c cr.2.1 → P c)
    (hCtorName : ∀ cr ∈ crs, P (.const cr.1.d.name))
    (hRecNamesP : ∀ n ∈ self.names.val, P (.const n))
    (hShapesConst : ∀ cr ∈ crs,
      ∀ (idx : Nat) (rsh : RawTerm) (nargs : Nat), cr.2.2[idx]? = some (some (rsh, nargs)) →
        ∀ rb, PeelRaw rsh (i0.params.val + idx) rb → ∀ c, LeafIn c rb → P c) :
    ∀ d ∈ decls,
      (∀ tyRaw, RawTermDenotes (termCell ck4.en.t.scope) d.ty tyRaw → ∀ c, LeafIn c tyRaw → P c) ∧
      (∀ np ni nm nmin rules k' ind, d.kind = .Recursor np ni nm nmin rules k' ind →
        ∀ r ∈ rules.val, ∀ rhsRaw, RawTermDenotes (termCell ck4.en.t.scope) r.rhs rhsRaw →
          ∀ c, LeafIn c rhsRaw → P c) := by
  have hIsP : ∀ iq ∈ Is, (∀ q ∈ iq.1, ∀ c, LeafIn c q.2 → P c) ∧
      (∀ c, LeafIn c iq.2.1.2 → P c) ∧ (∀ c, LeafIn c iq.2.2.2 → P c) := by
    intro iq hiq
    obtain ⟨info, hinfoMem, hInfoIn⟩ := List.Forall₂.mem_right hIs iq hiq
    obtain ⟨ind, hindMem, ⟨_, hMC⟩⟩ := List.Forall₂.mem_right hcertsM info hinfoMem
    obtain ⟨qsI', hrunI', hqsIC'⟩ := hRestConst info hinfoMem
    have hqsIEq : iq.1 = qsI' := varOK_list_det hInfoIn.1 hrunI'.1
    have hIdxP : ∀ q ∈ iq.1, ∀ c, LeafIn c q.2 → P c := by rw [hqsIEq]; exact hqsIC'
    obtain ⟨_, _, qsIM, xM, xMo, -, -, -, -, hOpenM, -, -⟩ := hMC
    have hVarAll : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals)
        (info.indices.val ++ [info.major, info.motive]) (iq.1 ++ [iq.2.1, iq.2.2]) :=
      forall₂_append' hInfoIn.1 (.cons hInfoIn.2.2.1 (.cons hInfoIn.2.2.2 .nil))
    have hAllEq := varOK_list_det hVarAll hOpenM.1
    have hLenI : iq.1.length = qsIM.length := by
      have h1 := hOpenM.1.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      have h2 := hInfoIn.1.length_eq
      omega
    obtain ⟨hqsEq, hTailEq⟩ := List.append_inj hAllEq hLenI
    have hMajEq : iq.2.1 = (xM, majorRaw ind.d.name levels.val pqs qsIM) := (List.cons.inj hTailEq).1
    have hMotEq : iq.2.2 = (xMo, motiveRaw qsIM xM (majorRaw ind.d.name levels.val pqs qsIM) elim) :=
      (List.cons.inj (List.cons.inj hTailEq).2).1
    have hMajP : ∀ c, LeafIn c iq.2.1.2 → P c := by
      intro c hc
      rw [hMajEq] at hc
      unfold majorRaw at hc
      rcases leafIn_foldl_app.mp hc with h1 | ⟨a, ha, hca⟩
      · rcases leafIn_foldl_app.mp h1 with hconst | ⟨a, ha, hca⟩
        · simp only [LeafIn] at hconst; subst hconst; exact hIndName ind hindMem
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; cases hca
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; cases hca
    have hMotP : ∀ c, LeafIn c iq.2.2.2 → P c := by
      intro c hc
      rw [hMotEq] at hc
      unfold motiveRaw at hc
      rcases leafIn_bindRaw.mp hc with ⟨q, hq, hcq⟩ | h1
      · rw [← hqsEq] at hq; exact hIdxP q hq c hcq
      · rcases leafIn_bindRaw.mp h1 with ⟨q, hq, hcq⟩ | h2
        · simp only [List.mem_singleton] at hq; subst hq; exact hMajP c (by rw [hMajEq]; exact hcq)
        · cases h2
    exact ⟨hIdxP, hMajP, hMotP⟩
  have hMvP : ∀ q ∈ Is.map (·.2.2), ∀ c, LeafIn c q.2 → P c := by
    intro q hq c hc
    obtain ⟨iq, hiq, rfl⟩ := List.mem_map.mp hq
    exact (hIsP iq hiq).2.2 c hc
  have hclen : crs.length = ctors.length := by
    have h0 := hcr.length_eq
    simp only [List.length_zip, hlen, min_self] at h0
    exact h0.symm.trans hlen.symm
  have hmlen : minors.length = crs.length := by
    have h0 := hcertsMin.length_eq
    simp only [List.length_zip, hlMA, hlo, min_self] at h0
    omega
  have hMinPair : ∀ (j : Nat) (hj : j < crs.length),
      (∀ zq, VarOK ck3.en.t.scope ck3.en.locals (minors[j]'(by omega)) zq → ∀ c, LeafIn c zq.2 → P c) ∧
      (∀ y, RuleIn self ck3.en.t.scope ck3.en.locals (ctors[j]'(by omega), ctor_args[j]'(by omega)) y →
        (∀ a ∈ y.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ q ∈ y.2.2.1, ∀ c, LeafIn c q.2 → P c) ∧
        (∀ dec ∈ y.2.2.2, P (.const dec.1) ∧ (∀ c, LeafIn c dec.2.1 → P c) ∧
          (∀ a ∈ dec.2.2.1, ∀ c, LeafIn c a → P c) ∧
          (∀ a ∈ dec.2.2.2.1, ∀ c, LeafIn c a → P c) ∧
          (∀ q ∈ dec.2.2.2.2, ∀ c, LeafIn c q.2 → P c))) := by
    intro j hj
    have hMCj := by simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hcertsMin).2 j hj (by simp [List.length_zip, hmlen, hlo]; omega)
    simp only [List.getElem_zip] at hMCj
    have hcrj : crs[j] ∈ crs := List.getElem_mem hj
    have hCtorEq : crs[j].1 = ctors[j]'(by omega) := by
      have h0 := by simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hcr).2 j (by simp [List.length_zip, hlen]; omega) hj
      simp only [List.getElem_zip] at h0
      exact h0.1
    have hRes := minorCert_leafIn (self := self) (P := P) rfl hMCj
      (hCtorConst _ hcrj) (hCtorName _ hcrj) hRecNamesP (by rw [hlenP]; exact hShapesConst _ hcrj)
    refine ⟨hRes.1, fun y hy => hRes.2 y (by rwa [hCtorEq])⟩
  have hMivP : ∀ q ∈ Mq, ∀ c, LeafIn c q.2 → P c := by
    intro q hq c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hlenM : minors.length = Mq.length := hMq.length_eq
    have hv := by simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hMq).2 j (by omega) hj
    exact (hMinPair j (by omega)).1 _ hv c hc
  have hRsP : ∀ y ∈ Rs,
      (∀ a ∈ y.2.1, ∀ c, LeafIn c a → P c) ∧
      (∀ q ∈ y.2.2.1, ∀ c, LeafIn c q.2 → P c) ∧
      (∀ dec ∈ y.2.2.2, P (.const dec.1) ∧ (∀ c, LeafIn c dec.2.1 → P c) ∧
        (∀ a ∈ dec.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ a ∈ dec.2.2.2.1, ∀ c, LeafIn c a → P c) ∧
        (∀ q ∈ dec.2.2.2.2, ∀ c, LeafIn c q.2 → P c)) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hRlen : Rs.length = crs.length := by
      have h0 := hR.length_eq
      simp only [List.length_zip] at h0
      omega
    have hRj := by simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hR).2 j (by simp [List.length_zip]; omega) hj
    simp only [List.getElem_zip] at hRj
    exact (hMinPair j (by omega)).2 _ hRj
  intro d hd
  obtain ⟨ik, -, hDO⟩ := List.Forall₂.mem_left hdecls hd
  exact declOut_leafIn hDO hPqsP hMvP hMivP
    (fun iq hiq => ⟨(hIsP iq hiq).1, (hIsP iq hiq).2.1⟩) hRsP

/-- Extracts the `j`-th recursor declaration, its matching `Is` entry, and the raw-term decoding
of its type from `List.Forall₂ (DeclOut …) decls (inds.zipIdx 0)`. -/
private theorem declOut_raw_at {self : inductive.Recursors} {inds : List inductive.Ind}
    {N : scope_backend.Storage} {pqs mqs Miv : List (U32 × RawTerm)}
    {pvs mvs mivs : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}
    {np nInds : Usize} {k : Bool} {decls : List env.Decl}
    (hDecls : List.Forall₂ (DeclOut self inds N pqs mqs Miv pvs mvs mivs Rs Is np nInds k)
      decls (inds.zipIdx 0))
    {j : Nat} (hj : j < inds.length) :
    ∃ (hjD : j < decls.length) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)),
      Is[j]? = some iq ∧ RawTermDenotes (termCell N) (decls[j]'hjD).ty (recTyRaw pqs mqs Miv iq) := by
  have hLen : decls.length = inds.length := by
    have := hDecls.length_eq; simpa only [List.length_zipIdx] using this
  have hjD : j < decls.length := hLen.symm ▸ hj
  have hjZ : j < (inds.zipIdx 0).length := by simpa only [List.length_zipIdx] using hj
  have hDO := (List.forall₂_iff_get.mp hDecls).2 j hjD hjZ
  simp only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] at hDO
  obtain ⟨iq, hIqAt, -, -, -, -, hRawD, -⟩ := hDO
  exact ⟨hjD, iq, hIqAt, hRawD⟩

/-- Shared core of `recursor_declarations_leaf` and `recursor_declarations_cone`: uses only
`ConeWorld` and `AllowedLeaf` on the former types to establish `K` directly on the opened
parameter and index binder domains (via `checked_local_ok`'s full-inference replay) alongside
raw-term decodings of `decls`, plus a delayed implication for the full `AllowedLeaf` conclusion. -/
private theorem recursor_declarations_cone_core {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32}
    {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hu : Δ.unsafe_ = false) (hCW : ConeHyp (engineWorld ck.en) K AllowNat AllowStr)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length)
    (hnames : inds.val.length ≤ recnames.val.length)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (hIndConst : ∀ i ∈ inds.val, RawLeafIn ck.en.t.scope i.d.ty (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr)) :
    (∃ (i0 : inductive.Ind) (pqs : List (U32 × RawTerm))
        (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
        (Miv : List (U32 × RawTerm)),
      inds.val[0]? = some i0 ∧
      pqs.length = i0.params.val ∧
      Is.length = inds.val.length ∧
      Miv.length = ctors.val.length ∧
      (∀ q ∈ pqs, ∀ c, ConstIn c q.2 → K c) ∧
      (∀ iq ∈ Is, ∀ q ∈ iq.1, ∀ c, ConstIn c q.2 → K c) ∧
      (∀ (j : Nat), j < inds.val.length →
        ∃ d iq, decls.val[j]? = some d ∧ Is[j]? = some iq ∧
          RawTermDenotes (termCell ck'.en.t.scope) d.ty (recTyRaw pqs (Is.map (·.2.2)) Miv iq))) ∧
    ((∀ i ∈ inds.val, SafeAllowed (engineWorld ck.en) K i.d.name) →
      (∀ cr ∈ crs, ∀ x, LeafIn x cr.2.1 → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x) →
      (∀ cr ∈ crs, SafeAllowed (engineWorld ck.en) K cr.1.d.name) →
      (∀ n ∈ recnames.val, SafeAllowed (engineWorld ck.en) K n) →
      (∀ i0, inds.val[0]? = some i0 → ∀ cr ∈ crs,
        ∀ (idx : Nat) (rsh : RawTerm) (nargs : Nat), cr.2.2[idx]? = some (some (rsh, nargs)) →
          ∀ rb, PeelRaw rsh (i0.params.val + idx) rb → ∀ x, LeafIn x rb → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x) →
      ∀ d ∈ decls.val,
        (∀ tyRaw, RawTermDenotes (termCell ck'.en.t.scope) d.ty tyRaw →
          ∀ x, LeafIn x tyRaw → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x) ∧
        (∀ np ni nm nmin rules k' ind, d.kind = .Recursor np ni nm nmin rules k' ind →
          ∀ r ∈ rules.val, ∀ rhsRaw, RawTermDenotes (termCell ck'.en.t.scope) r.rhs rhsRaw →
            ∀ x, LeafIn x rhsRaw → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x)) := by
  unfold inductive.recursor_declarations at h
  obtain ⟨⟨reclevels, t⟩, hpl, h⟩ := bind_eq_ok h
  obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
  obtain ⟨first, firstRead, h⟩ := bind_eq_ok h
  have firstEq := Result.ok_injective (firstRead.symm.trans hi0)
  subst first
  obtain ⟨⟨r, ck1⟩, hbl, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok params =>
  obtain ⟨⟨r1, ck2⟩, hmi, h⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok infos =>
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨motives, hmots, h⟩ := bind_eq_ok h
  obtain ⟨⟨r2, ck3⟩, hmp, h⟩ := bind_eq_ok h
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val2 =>
  obtain ⟨minors, ctor_args⟩ := val2
  obtain ⟨⟨decls0, ck4⟩, hdecl, h⟩ := bind_eq_ok h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
  obtain ⟨hd, hc4⟩ := h'
  subst hd hc4
  -- Level step `ck.en → { ck.en with t }`
  obtain ⟨hinvT, hoT, hXT, hsT, hxLT⟩ := hinv.level_step ho (terms_param_levels_steps hpl)
  have hqT : QuotePost rows G Δ ck.en { ck.en with t := t } G :=
    QuotePost.of_terms hinvT hoT (by rw [hsT]; exact TermArenasExtend.refl _) hxLT hXT
  have hi0v : inds.val[0]? = some i0 := by
    have := Layered.Nbe.slice_index_usize_eq hi0; simpa using this
  have hty0 : i0.d.ty.val < termLen t.scope := by
    rw [hsT]; exact htys i0 (List.mem_of_getElem? hi0v)
  have hCW_T := hCW.of_quotePost ho hqT
  -- Parameter locals: both `ok` and `cone`
  obtain ⟨G1, pqs, hq1, hgI1, hst1, hrunP, hfrP, hpeelP, hlenP, -⟩ :=
    binder_locals_ok hbl hinvT hoT hty0 (hgI.mono hqT.xN hqT.xL)
  have hblUn : inductive.binder_locals_loop { start := 0#usize, «end» := i0.params }
      { ck with en := { ck.en with t } } i0.d.ty (alloc.vec.Vec.new U32) = Result.ok (.Ok params, ck1) := by
    unfold inductive.binder_locals at hbl; exact hbl
  obtain ⟨G1c, pqsC, hq1c, hrunPC, hPqsConst, hLS1, hLC1⟩ :=
    binder_locals_loop_cone _ _ _ _ _ hblUn params ck1 rfl G Δ hinvT hoT hty0 hu hCW_T
      (hgI.mono hqT.xN hqT.xL) ([] : List _) ⟨.nil, .nil⟩ (fun _ => False)
      (fun _ h0 => h0.elim) (fun _ _ _ _ h0 => h0.elim) (fun _ _ _ _ h0 => h0.elim)
      (by rw [hsT]; exact hcls i0 (List.mem_of_getElem? hi0v))
      (by
        obtain ⟨re, hre, hpe⟩ := hIndConst i0 (List.mem_of_getElem? hi0v)
        exact ⟨re, by rw [hsT]; exact hre, fun cn hcn => (evalLeaf_of_env_known_eq hqT.env hqT.known).mpr (hpe cn hcn)⟩)
  simp only [List.nil_append] at hrunPC
  have hpqsEq : pqs = pqsC := varOK_list_det hrunP.1 hrunPC.1
  subst hpqsEq
  have hq01 := hqT.trans hq1
  have hq01c := hqT.trans hq1c
  have hclsT : ∀ i ∈ inds.val, RawScoped t.scope i.d.ty (fun _ => False) := fun i hi => by
    rw [hsT]; exact hcls i hi
  obtain ⟨hTP, -, hLP⟩ := hpeelP.choose_spec.2 (fun _ => False) (fun _ h0 => h0.elim) (fun _ _ _ _ h0 => h0.elim)
    (hclsT i0 (List.mem_of_getElem? hi0v))
  have htys1 : ∀ i ∈ inds.val, i.d.ty.val < termLen ck1.en.t.scope := fun i hi =>
    lt_of_lt_of_le (htys i hi) (arenaLen_le_of_extends ho.store.terms.store.packed hq1.outer.store.terms.store.packed hq01.xN.packed)
  have hdp : (alloc.vec.Vec.deref params).val = params.val := by simp [alloc.vec.Vec.deref]
  -- Motive infos: both `ok` and `cone`
  obtain ⟨G2, qsM, hq2, hgI2, hst2, hcertsM, hrunM, hfrM, -⟩ := motive_infos_ok hmi hq1.inv hq1.outer htys1
    (by rw [hdp]; exact hrunP.1) (fun q hq => by obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hrunP.1 _ hq; exact hv.lt_len)
    hLP (fun i hi => (hclsT i hi).mono hq1.xN fun _ h0 => h0) hgI1
  have hCW1 := hCW.of_quotePost ho hq01c
  have hmiUn : ∃ iter, sliceRest iter = inds.val ∧
      inductive.motive_infos_loop (alloc.vec.Vec.deref params) levels iter ck1 elim (alloc.vec.Vec.new inductive.Info) =
        Result.ok (.Ok infos, ck2) := by
    unfold inductive.motive_infos SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hmi
    obtain ⟨iter, hiter, hmi⟩ := bind_eq_ok hmi
    cases Result.ok_injective hiter
    exact ⟨_, by simp [sliceRest], hmi⟩
  obtain ⟨iterM, hiterM, hmiL⟩ := hmiUn
  obtain ⟨G2c, restM, hq2c, hinfEq, hRestConst⟩ := motive_infos_loop_cone (alloc.vec.Vec.deref params) levels elim
    iterM ck1 (alloc.vec.Vec.new inductive.Info) _ hmiL infos ck2 rfl G1c Δ hq1c.inv hq1c.outer
    (by rw [hiterM]; exact htys1) hu hCW1 pqs (by rw [hdp]; exact hrunP.1) hLP hLC1
    (by rw [hiterM]; exact fun i hi => (hclsT i hi).mono hq1.xN fun _ h0 => h0)
    (by
      rw [hiterM]; intro i hi
      obtain ⟨re, hre, hpe⟩ := (hIndConst i hi).mono hq01.xN
      exact ⟨re, hre, fun cn hcn => (evalLeaf_of_env_known_eq hq01c.env hq01c.known).mpr (hpe cn hcn)⟩)
    hgI1
  have hRestEq : infos.val = restM := by simpa [alloc.vec.Vec.new] using hinfEq
  have hq02 := hq01.trans hq2
  -- Motives and `Is`
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  have hmotv : motives.val = infos.val.map (·.motive) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hmots
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hmots
    obtain ⟨l, hl, hmots⟩ := bind_eq_ok hmots
    have hl' := iterToList_spec (map_pops (f := inductive.recursor_declarations.closure.Insts.CoreOpsFunctionFnMutTupleShared0InfoU32) slice_pops (g := fun _ (x : inductive.Info) => x.motive)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, rfl⟩)) _ _ _ hl
    split at hmots
    · cases Result.ok_injective hmots
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest, alloc.vec.Vec.deref]
    · simp at hmots
  obtain ⟨Is, hIs, hord, hmopw, hqsM⟩ := infos_split hrunM.1 hrunM.2
  have hIlen : Is.length = inds.val.length := by rw [← hIs.length_eq, hcertsM.length_eq]
  obtain ⟨iq0, hiq0⟩ : ∃ iq0, iq0 ∈ Is := by
    cases Is with
    | nil =>
      have : inds.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hIlen.symm)
      rw [this] at hi0v; simp at hi0v
    | cons iq _ => exact ⟨iq, List.mem_cons_self⟩
  obtain ⟨info0, _, hI0⟩ := List.Forall₂.mem_right hIs _ hiq0
  have hvmo0 : VarOK ck2.en.t.scope ck2.en.locals info0.motive iq0.2.2 := hI0.2.2.2
  have hne2 : ck2.en.locals.val ≠ [] := by
    intro hnil; have := hvmo0.lt_len; rw [hnil] at this; simp at this
  have hdm : (alloc.vec.Vec.deref motives).val = motives.val := by simp [alloc.vec.Vec.deref]
  have hmq : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals) (alloc.vec.Vec.deref motives).val (Is.map (·.2.2)) := by
    rw [hdm, hmotv, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hIs.imp fun _ _ h0 => h0.2.2.2
  -- Minor premises and declarations
  obtain ⟨G3, hq3, hgI3, hst3, hlMA, opens, hlo, hcertsMin, hopw, hopf, ⟨Mq, hMq, hMqo, hMqf⟩, -⟩ := minor_premises_ok hmp hq2.inv hq2.outer hne2
    (by rw [hdp]; exact (hrunP.grow hq2.xN hq2.locals).1) hmq (hcr.imp fun _ _ hc => hc.mono hq02.xN) hlen hgI2
  have hq03 := hq02.trans hq3
  have hq13 := hq2.trans hq3
  have hn2 : 0 < ck2.en.locals.val.length := List.length_pos_iff.mpr hne2
  have hdmi : (alloc.vec.Vec.deref minors).val = minors.val := by simp [alloc.vec.Vec.deref]
  have hPv : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) (alloc.vec.Vec.deref params).val pqs := by
    rw [hdp]; exact (hrunP.grow hq13.xN hq13.locals).1
  have hMv : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) (alloc.vec.Vec.deref motives).val (Is.map (·.2.2)) :=
    hmq.imp fun _ _ hv => hv.grow hq3.xN hq3.locals
  have hMiv : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) (alloc.vec.Vec.deref minors).val Mq := by
    rw [hdmi]; exact hMq
  have hsP := recursor_params_small hrunP.2 hrunP.1 (hfrM _ (hord iq0 hiq0).2)
  have hsM : (Is.map (·.2.2)).length < 2 ^ 32 :=
    length_lt_of_pairwise_pos hmopw fun q hq => by
      obtain ⟨iq, hiq, rfl⟩ := List.mem_map.mp hq
      have := (hord iq hiq).1.2; omega
  have hsMi : Mq.length < 2 ^ 32 := length_lt_of_pairwise_pos hMqo fun q hq => lt_of_lt_of_le hn2 (hMqf q hq)
  generalize hself : (⟨recnames, recps, alloc.vec.Vec.deref reclevels, k, alloc.vec.Vec.deref params,
    alloc.vec.Vec.deref motives, alloc.vec.Vec.deref minors⟩ : inductive.Recursors) = self at hdecl
  obtain ⟨Rs, hR3⟩ := zip_chain
    (C := fun (x : inductive.Ctor × (CtorArgsT × List (U32 × RawTerm))) r =>
      RuleIn self ck3.en.t.scope ck3.en.locals (x.1, x.2.1) r)
    (fun x cr ma hx hma => by
      obtain ⟨y, hy⟩ := MinorCert.ruleIn (self := self) hma hn2 (by rw [← hself]; exact hnames)
      rw [hx.1] at hy; exact ⟨y, hy⟩) hlen (by simp [hlMA, hlo]) (hcr.imp fun _ _ hc => hc.mono hq02.xN) hcertsMin
  have hR := forall₂_zip_zip_fst (by rw [hlo, hlMA]) hR3
  obtain ⟨hck4, hok4, hx4, hsc4, hdecls⟩ := declarations_ok (self := self) ck3.en.t.scope
    (by rw [← hself]; exact varOK_args hPv) (by rw [← hself]; exact varOK_args hMv)
    (by rw [← hself]; exact varOK_args hMiv) (by rw [← hself]; exact hPv) (by rw [← hself]; exact hMv)
    (by rw [← hself]; exact hMiv)
    (by rw [← hself]; exact ⟨by rw [hPv.length_eq]; exact hsP, by rw [hMv.length_eq]; exact hsM,
      by rw [hMiv.length_eq]; exact hsMi⟩)
    (by simpa [alloc.vec.Vec.deref] using hIs.imp fun _ _ hI => hI.grow hq3.xN hq3.locals)
    (by simpa [alloc.vec.Vec.deref] using hR) hi0v hq3.outer.store (TermArenasExtend.refl _) hdecl
  have hIsK : ∀ iq ∈ Is, ∀ q ∈ iq.1, ∀ c, ConstIn c q.2 → K c := by
    intro iq hiq q hq c hc
    obtain ⟨info, hinfoMem, hInfoOK⟩ := List.Forall₂.mem_right hIs iq hiq
    obtain ⟨qsI, hrunI, hqC⟩ := hRestConst info (by rwa [← hRestEq])
    have hEq : iq.1 = qsI := varOK_list_det hInfoOK.1 hrunI.1
    exact (hqC q (hEq ▸ hq)).2 c hc
  have hMivLen : Mq.length = ctors.val.length := by
    have h1 := hcertsMin.length_eq
    have h2 := hcr.length_eq
    simp only [List.length_zip] at h1 h2
    rw [← hMq.length_eq]; omega
  refine ⟨⟨i0, pqs, Is, Mq, hi0v, hlenP, hIlen, hMivLen, fun q hq => (hPqsConst q hq).2, hIsK, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨hjD, iq, hIqAt, hRawD⟩ := declOut_raw_at hdecls hj
    exact ⟨decls0.val[j]'hjD, iq, List.getElem?_eq_getElem hjD, hIqAt, hRawD⟩
  · intro hIndName hCtorConst hCtorName hRecName hShapesConst
    exact recursor_declarations_cone_finish hlenP hlen (hcr.imp fun _ _ hc => hc.mono hq02.xN) hIs
      (hcertsM.imp fun _ _ hc => by obtain ⟨n, -, hmc⟩ := hc; exact ⟨n, hmc⟩)
      (fun info hinfo => by
        obtain ⟨qsI, hrunI, hqC⟩ := hRestConst info (by rwa [← hRestEq])
        exact ⟨qsI, hrunI, fun q hq cn hcn => ((evalLeaf_of_env_known_eq hq01c.env hq01c.known).mp ((hqC q hq).1 cn hcn)).toAllowed⟩)
      (by
        have hlenE : (alloc.vec.Vec.deref params).val.length = pqs.length := by rw [hdp, hrunP.1.length_eq]
        rw [← hlenE]; exact hcertsMin)
      hMq hR hlMA (by omega)
      hdecls
      (fun q hq c hc => ((evalLeaf_of_env_known_eq hqT.env hqT.known).mp ((hPqsConst q hq).1 c hc)).toAllowed)
      hIndName hCtorConst hCtorName (by rw [← hself]; exact hRecName) (hShapesConst i0 hi0v)

/-- Every leaf (constant, projection owner, or Nat/String literal) occurring in a recursor type or
computation rule right-hand side produced by `inductive::recursor_declarations` in a safe
`ConeWorld` satisfies `AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr`, provided the formers,
constructors, names, and peeled recursive field shapes are closed under `EvalLeaf`/`AllowedLeaf`. -/
theorem recursor_declarations_leaf {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32}
    {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    {K : U32 → Prop} {AllowNat AllowStr : Prop}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hu : Δ.unsafe_ = false) (hCW : ConeWorld (engineWorld ck.en) K AllowNat AllowStr)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length)
    (hnames : inds.val.length ≤ recnames.val.length)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (hIndConst : ∀ i ∈ inds.val, RawLeafIn ck.en.t.scope i.d.ty (EvalLeaf (engineWorld ck.en) K AllowNat AllowStr))
    (hIndName : ∀ i ∈ inds.val, SafeAllowed (engineWorld ck.en) K i.d.name)
    (hCtorConst : ∀ cr ∈ crs, ∀ x, LeafIn x cr.2.1 → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x)
    (hCtorName : ∀ cr ∈ crs, SafeAllowed (engineWorld ck.en) K cr.1.d.name)
    (hRecName : ∀ n ∈ recnames.val, SafeAllowed (engineWorld ck.en) K n)
    (hShapesConst : ∀ i0, inds.val[0]? = some i0 → ∀ cr ∈ crs,
      ∀ (idx : Nat) (rsh : RawTerm) (nargs : Nat), cr.2.2[idx]? = some (some (rsh, nargs)) →
        ∀ rb, PeelRaw rsh (i0.params.val + idx) rb → ∀ x, LeafIn x rb → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x) :
    ∀ d ∈ decls.val,
      (∀ tyRaw, RawTermDenotes (termCell ck'.en.t.scope) d.ty tyRaw →
        ∀ x, LeafIn x tyRaw → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x) ∧
      (∀ np ni nm nmin rules k' ind, d.kind = .Recursor np ni nm nmin rules k' ind →
        ∀ r ∈ rules.val, ∀ rhsRaw, RawTermDenotes (termCell ck'.en.t.scope) r.rhs rhsRaw →
          ∀ x, LeafIn x rhsRaw → AllowedLeaf (engineWorld ck.en) K AllowNat AllowStr x) :=
  (recursor_declarations_cone_core h hinv ho hu (.inl hCW) htys hcls hcr hlen hnames hgI hIndConst).2
    hIndName hCtorConst hCtorName hRecName hShapesConst


/-- Every constant occurring in a recursor type or computation rule right-hand side produced by
`inductive::recursor_declarations` in a safe `ConeWorld` satisfies `SafeAllowed (engineWorld ck.en) K`,
provided the formers, constructors, names, and peeled recursive field shapes are closed under `SafeAllowed`. -/
theorem recursor_declarations_cone {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32}
    {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    {K : U32 → Prop}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hu : Δ.unsafe_ = false) (hCW : ConeWorld (engineWorld ck.en) K True True)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length)
    (hnames : inds.val.length ≤ recnames.val.length)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (hIndConst : ∀ i ∈ inds.val, RawConstIn ck.en.t.scope i.d.ty (SafeAllowed (engineWorld ck.en) K))
    (hIndName : ∀ i ∈ inds.val, SafeAllowed (engineWorld ck.en) K i.d.name)
    (hCtorConst : ∀ cr ∈ crs, ∀ c, ConstIn c cr.2.1 → SafeAllowed (engineWorld ck.en) K c)
    (hCtorName : ∀ cr ∈ crs, SafeAllowed (engineWorld ck.en) K cr.1.d.name)
    (hRecName : ∀ n ∈ recnames.val, SafeAllowed (engineWorld ck.en) K n)
    (hShapesConst : ∀ i0, inds.val[0]? = some i0 → ∀ cr ∈ crs,
      ∀ (idx : Nat) (rsh : RawTerm) (nargs : Nat), cr.2.2[idx]? = some (some (rsh, nargs)) →
        ∀ rb, PeelRaw rsh (i0.params.val + idx) rb → ∀ c, ConstIn c rb → SafeAllowed (engineWorld ck.en) K c) :
    ∀ d ∈ decls.val,
      (∀ tyRaw, RawTermDenotes (termCell ck'.en.t.scope) d.ty tyRaw →
        ∀ c, ConstIn c tyRaw → SafeAllowed (engineWorld ck.en) K c) ∧
      (∀ np ni nm nmin rules k' ind, d.kind = .Recursor np ni nm nmin rules k' ind →
        ∀ r ∈ rules.val, ∀ rhsRaw, RawTermDenotes (termCell ck'.en.t.scope) r.rhs rhsRaw →
          ∀ c, ConstIn c rhsRaw → SafeAllowed (engineWorld ck.en) K c) := by
  have hL := recursor_declarations_leaf (AllowNat := True) (AllowStr := True)
    h hinv ho hu hCW htys hcls hcr hlen hnames hgI
    (fun i hi => by
      obtain ⟨r, hr, hp⟩ := hIndConst i hi
      exact ⟨r, hr, fun x hx => by cases x with | const c => exact ⟨hp c (leafIn_const_iff.mp hx), fun _ _ => trivial⟩ | nat | str => trivial⟩)
    hIndName
    (fun cr hcr' x hx => by cases x with | const c => exact hCtorConst cr hcr' c (leafIn_const_iff.mp hx) | nat | str => trivial)
    hCtorName hRecName
    (fun i0 hi0 cr hcr' idx rsh nargs hget rb hpeel x hx => by
      cases x with | const c => exact hShapesConst i0 hi0 cr hcr' idx rsh nargs hget rb hpeel c (leafIn_const_iff.mp hx) | nat | str => trivial)
  intro d hd
  obtain ⟨h1, h2⟩ := hL d hd
  exact ⟨fun tyRaw htr c hc => h1 tyRaw htr (.const c) (leafIn_const_iff.mpr hc),
    fun np ni nm nmin rules k' ind hk r hr rhsRaw hrr c hc =>
      h2 np ni nm nmin rules k' ind hk r hr rhsRaw hrr (.const c) (leafIn_const_iff.mpr hc)⟩

/-- Upgrades `SafeAllowed (engineWorld en) K c` to `K c` for any constant or projection owner `c`
occurring in a term `e` satisfying `SafeHeads` over the `clearRules`-updated environment table,
given `K` on the generated declaration names. -/
theorem safeAllowed_to_K_of_clearRules {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {N : scope_backend.Storage} {decls : List env.Decl} {K : U32 → Prop} {e c : U32}
    (htab : EnvRows en.env rows)
    (hNames : CTermNames (fun u : U32 => termCell N u.val) e c)
    (hSafeH : SafeHeads (termCell N)
      ((decls.map clearRules).foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        rows) e)
    (hGen : ∀ dg ∈ decls, K dg.name)
    (hSA : SafeAllowed (engineWorld en) K c) : K c := by
  by_cases hInGen : ∃ dg ∈ decls, dg.name = c
  · obtain ⟨dg, hdgMem, rfl⟩ := hInGen
    exact hGen dg hdgMem
  · push Not at hInGen
    have hNoGen : ∀ x ∈ decls.map clearRules, x.name ≠ c := by
      intro x hx hEq
      obtain ⟨dg, hdgMem, rfl⟩ := List.mem_map.mp hx
      exact hInGen dg hdgMem ((clearRules_name dg).symm.trans hEq)
    obtain ⟨rowC, hRow4C, hRowU, hRowP⟩ := hSafeH c hNames
    have hRowC : rows c = some rowC :=
      (foldl_update_eq_of_forall_ne env.Decl.name id (decls.map clearRules) rows c hNoGen).symm.trans hRow4C
    exact hSA ⟨declInfo rowC, by rw [engineWorld_decl_rows htab, hRowC]; rfl, ⟨hRowU, hRowP⟩⟩

private theorem piDoms_close_constIn {x : U32} :
    ∀ (t : RawTerm) (k : Nat),
      (piDoms (t.close x k)).map (fun d c => ConstIn c d) = (piDoms t).map (fun d c => ConstIn c d)
  | .pi a b, k => by
    simp only [RawTerm.close, piDoms, List.map_cons]
    exact congrArg₂ List.cons (funext fun c => propext constIn_close) (piDoms_close_constIn b (k + 1))
  | .free _, _ => by simp only [RawTerm.close]; split <;> rfl
  | .bound _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _
  | .letE _ _ _, _ | .proj _ _ _, _ | .natLit _, _ | .strLit _, _ => rfl

private theorem piDoms_bindRaw_constIn :
    ∀ (xs : List (U32 × RawTerm)) (b : RawTerm),
      (piDoms (bindRaw false xs b)).map (fun d c => ConstIn c d) =
        xs.map (fun q c => ConstIn c q.2) ++ (piDoms b).map (fun d c => ConstIn c d)
  | [], _ => rfl
  | _ :: rest, b => by
    simp only [bindRaw, List.map_cons, List.cons_append]
    exact congrArg (List.cons _) ((piDoms_close_constIn _ 0).trans (piDoms_bindRaw_constIn rest b))

/-- Runs `recursor_declarations_ok` and pairs its exact 13 witnesses with two delayed cone-closure
implications:
1. given a safe `ConeWorld`, closed inputs, `K` on `recnames`, and `SafeHeads` on every generated
   recursor type over the rule-cleared environment table, every constant and projection owner
   (`ConstIn`) in `pqs`, `Is` (indices, major, motive), and `Miv` satisfies `K`;
2. given only `Δ.unsafe_ = false`, a direct operational `ConeEvalWorld` for `K0` at
   `P_proj := SafeAllowed (engineWorld ck.en) K0`, and `SafeAllowed` on the former types (with no
   `recnames`, constructor, shape, or `SafeHeads` premises), every constant and projection owner
   (`ConstIn`) in `pqs` and every sort’s index domains `iq.1` satisfies `K0`.
The same parameter witnesses carry consecutive local IDs along the literal Π prefix, and every
newly appended local is value-free with a full-checking inference replay (`NewLocalsReplayed`). -/
theorem recursor_inputs_cone {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length) (hnames : inds.val.length ≤ recnames.val.length)
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ (G' : Ghost) (self : inductive.Recursors) (i0 : inductive.Ind) (pqs : List (U32 × RawTerm))
      (infos : List inductive.Info) (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
      (qsM : List (U32 × RawTerm)) (n0 : Nat) (ms : List U32) (cas : List CtorArgsT)
      (opens : List (List (U32 × RawTerm))) (Miv : List (U32 × RawTerm))
      (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)),
      QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      self.names = recnames ∧ self.universes = recps ∧ self.k = k ∧ inds.val[0]? = some i0 ∧
      List.Forall₂ (fun l p => arenaCell ck'.en.t.u.levels l.val = some (.Param p)) self.levels.val recps.val ∧
      pqs.length = i0.params.val ∧ List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) self.params.val pqs ∧
      (∃ e', PiPeel (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ck'.gadgets i0.d.ty pqs e') ∧
      self.motives.val = infos.map (·.motive) ∧
      List.Forall₂ (fun i info => ∃ n, MotiveCert (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets n pqs levels elim i info)
        inds.val infos ∧
      List.Forall₂ (InfoIn ck'.en.t.scope ck'.en.locals) infos Is ∧ (∀ iq ∈ Is, InfoOrd iq) ∧
      qsM = Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ∧
      self.minors.val = ms ∧ List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) ms Miv ∧
      Miv.length = ctors.val.length ∧ Miv.length < 2 ^ 32 ∧ 0 < n0 ∧
      List.Forall₂ (fun cr x => MinorCert ck'.en.t.scope ck'.en.locals ck'.gadgets n0 self.params.val.length inds.val
        levels.val pqs (Is.map (·.2.2)) cr x.1 x.2.1 x.2.2) crs (ms.zip (cas.zip opens)) ∧
      List.Forall₂ (RuleIn self ck'.en.t.scope ck'.en.locals) (ctors.val.zip cas) Rs ∧
      (pqs ++ qsM ++ opens.flatten).Pairwise (fun a b => a.1.val < b.1.val) ∧
      List.Forall₂ (DeclOut self inds.val ck'.en.t.scope pqs (Is.map (·.2.2)) Miv
        (pqs.map fun q => RawTerm.free q.1) ((Is.map (·.2.2)).map fun q => RawTerm.free q.1)
        (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds) k) decls.val (inds.val.zipIdx 0) ∧
      TeleScoped (fun _ => False) pqs ∧
      (∀ {K : U32 → Prop},
        Δ.unsafe_ = false →
        ConeWorld (engineWorld ck.en) K True True →
        (∀ i ∈ inds.val, RawConstIn ck.en.t.scope i.d.ty (SafeAllowed (engineWorld ck.en) K)) →
        (∀ i ∈ inds.val, SafeAllowed (engineWorld ck.en) K i.d.name) →
        (∀ cr ∈ crs, ∀ c, ConstIn c cr.2.1 → SafeAllowed (engineWorld ck.en) K c) →
        (∀ cr ∈ crs, SafeAllowed (engineWorld ck.en) K cr.1.d.name) →
        (∀ n ∈ recnames.val, K n) →
        (∀ cr ∈ crs, ∀ (idx : Nat) (rsh : RawTerm) (nargs : Nat),
          cr.2.2[idx]? = some (some (rsh, nargs)) →
          ∀ rb, PeelRaw rsh (i0.params.val + idx) rb →
            ∀ c, ConstIn c rb → SafeAllowed (engineWorld ck.en) K c) →
        (∀ d ∈ decls.val, SafeHeads (termCell ck'.en.t.scope)
          ((decls.val.map clearRules).foldl
            (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows) d.ty) →
        (∀ q ∈ pqs, ∀ c, ConstIn c q.2 → K c) ∧
        (∀ iq ∈ Is,
          (∀ q ∈ iq.1, ∀ c, ConstIn c q.2 → K c) ∧
          (∀ c, ConstIn c iq.2.1.2 → K c) ∧
          (∀ c, ConstIn c iq.2.2.2 → K c)) ∧
        (∀ q ∈ Miv, ∀ c, ConstIn c q.2 → K c)) ∧
      (∀ {K0 : U32 → Prop},
        Δ.unsafe_ = false →
        ConeEvalWorld (engineWorld ck.en) K0 (SafeAllowed (engineWorld ck.en) K0) True True →
        (∀ i ∈ inds.val, RawConstIn ck.en.t.scope i.d.ty (SafeAllowed (engineWorld ck.en) K0)) →
        (∀ q ∈ pqs, ∀ c, ConstIn c q.2 → K0 c) ∧
        (∀ iq ∈ Is, ∀ q ∈ iq.1, ∀ c, ConstIn c q.2 → K0 c)) ∧
      (∀ r, RawTermDenotes (termCell ck.en.t.scope) i0.d.ty r → LiteralBinderIds r ck.en.locals.val.length pqs) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  obtain ⟨G', self, i0, pqs, infos, Is, qsM, n0, ms, cas, opens, Miv, Rs,
    hq, hgI', hgad, hselfN, hselfU, hselfK, hi0, hlv, hpLen, hPv, hPeel, hMotV, hMotC, hIs, hOrd,
    hqsM, hMinV, hMiv, hMivLen, hMivSmall, hn0, hMinC, hRs, hpw, hDecls, hTele, hlit, hrep⟩ :=
    recursor_declarations_ok h hinv ho htys hcr hlen hnames hcls hgI
  have hIsLen : Is.length = inds.val.length := hIs.length_eq.symm.trans hMotC.length_eq.symm
  have h0Lt : 0 < inds.val.length := by
    cases hinds : inds.val with
    | nil => rw [hinds] at hi0; simp at hi0
    | cons _ _ => simp
  have h0Is : 0 < Is.length := hIsLen.symm ▸ h0Lt
  refine ⟨G', self, i0, pqs, infos, Is, qsM, n0, ms, cas, opens, Miv, Rs,
    hq, hgI', hgad, hselfN, hselfU, hselfK, hi0, hlv, hpLen, hPv, hPeel, hMotV, hMotC, hIs, hOrd,
    hqsM, hMinV, hMiv, hMivLen, hMivSmall, hn0, hMinC, hRs, hpw, hDecls, hTele, ?_, ?_, hlit, hrep⟩
  · intro K hu hCW hIndConst hIndName hCtorConst hCtorName hRecK hShapesConst hSafeHeads
    have hCone := recursor_declarations_cone h hinv ho hu hCW htys hcls hcr hlen hnames hgI
      hIndConst hIndName hCtorConst hCtorName (fun n hn _ => hRecK n hn) (fun i0' hi0' => by
        have hEq : i0' = i0 := Option.some.inj (hi0'.symm.trans hi0)
        subst hEq; exact hShapesConst)
    have hGenK : ∀ dg ∈ decls.val, K dg.name := by
      intro dg hdgMem
      obtain ⟨_, -, hDO⟩ := List.Forall₂.mem_left hDecls hdgMem
      obtain ⟨_, -, hNmAt, -⟩ := hDO
      rw [hselfN] at hNmAt
      exact hRecK dg.name (List.mem_of_getElem? hNmAt)
    have hDeclTyK : ∀ d ∈ decls.val, ∀ raw, RawTermDenotes (termCell ck'.en.t.scope) d.ty raw →
        ∀ c, ConstIn c raw → K c := fun d hd raw hRaw c hc =>
      safeAllowed_to_K_of_clearRules ho.env.table (cTermNames_of_constIn (fun _ => rfl) hRaw hc)
        (hSafeHeads d hd) hGenK ((hCone d hd).1 raw hRaw c hc)
    have hRecTyAt : ∀ (j : Nat) (hj : j < inds.val.length) iq, Is[j]? = some iq →
        ∀ c, ConstIn c (recTyRaw pqs (Is.map (·.2.2)) Miv iq) → K c := by
      intro j hj iq hIqAt c hc
      obtain ⟨hjD, iq', hIqAt', hRawD⟩ := declOut_raw_at hDecls hj
      have hIqEq : iq' = iq := Option.some.inj (hIqAt'.symm.trans hIqAt)
      subst iq'
      exact hDeclTyK (decls.val[j]'hjD) (List.getElem_mem hjD) _ hRawD c hc
    have hRecTy0 : ∀ c, ConstIn c (recTyRaw pqs (Is.map (·.2.2)) Miv (Is[0]'h0Is)) → K c :=
      hRecTyAt 0 h0Lt (Is[0]'h0Is) (List.getElem?_eq_getElem h0Is)
    refine ⟨?_, ?_, ?_⟩
    · intro q hq c hc
      exact hRecTy0 c (constIn_bindRaw.mpr (.inl ⟨q, hq, hc⟩))
    · intro iq hiq
      obtain ⟨j, hjIs, rfl⟩ := List.getElem_of_mem hiq
      have hj : j < inds.val.length := hIsLen ▸ hjIs
      have hRecJ := hRecTyAt j hj (Is[j]'hjIs) (List.getElem?_eq_getElem hjIs)
      refine ⟨?_, ?_, ?_⟩
      · intro q hq c hc
        exact hRecJ c (constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inr
          (constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inl ⟨q, hq, hc⟩))))))))
      · intro c hc
        exact hRecJ c (constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inr
          (constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inr
            (constIn_bindRaw.mpr (.inl ⟨(Is[j]'hjIs).2.1, List.mem_singleton_self _, hc⟩))))))))))
      · intro c hc
        exact hRecJ c (constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inl
          ⟨(Is[j]'hjIs).2.2, List.mem_map_of_mem (List.getElem_mem hjIs), hc⟩))))
    · intro q hq c hc
      exact hRecTy0 c (constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inr
        (constIn_bindRaw.mpr (.inl ⟨q, hq, hc⟩))))))
  · intro K0 hu hCW0 hIndConst0
    have hCW0' : ConeEvalWorld (engineWorld ck.en) K0 (EvalAllowed (engineWorld ck.en) K0 True) True True :=
      hCW0.of_quotePost ho (QuotePost.refl hinv ho) (fun _ h => ⟨h, fun _ _ => trivial⟩)
    obtain ⟨i0', pqs', Is', Miv', hi0', hpLen', hIsLen', hMivLen', hPqs0, hIs0, hRawAt'⟩ :=
      (recursor_declarations_cone_core (AllowNat := True) (AllowStr := True) h hinv ho hu (.inr hCW0') htys hcls hcr hlen hnames hgI
        (fun i hi => by
          obtain ⟨r, hr, hp⟩ := hIndConst0 i hi
          exact ⟨r, hr, fun x hx => by cases x with | const c => exact ⟨hp c (leafIn_const_iff.mp hx), fun _ _ => trivial⟩ | nat | str => trivial⟩)).1
    have hi0Eq : i0' = i0 := Option.some.inj (hi0'.symm.trans hi0)
    subst hi0Eq
    have hDomsAt : ∀ (j : Nat) (hj : j < inds.val.length) iq, Is[j]? = some iq →
        ∃ iq' ∈ Is',
          pqs.map (fun q c => ConstIn c q.2) = pqs'.map (fun q c => ConstIn c q.2) ∧
          iq.1.map (fun q c => ConstIn c q.2) = iq'.1.map (fun q c => ConstIn c q.2) := by
      intro j hj iq hIqAt
      obtain ⟨hjD, iq1, hIqAt1, hRaw1⟩ := declOut_raw_at hDecls hj
      have hIqEq : iq1 = iq := Option.some.inj (hIqAt1.symm.trans hIqAt)
      subst iq1
      obtain ⟨d', iq', hdAt', hIqAt', hRaw2⟩ := hRawAt' j hj
      have hdEq : d' = decls.val[j]'hjD := Option.some.inj (hdAt'.symm.trans (List.getElem?_eq_getElem hjD))
      subst hdEq
      have hDoms := congrArg (fun t => (piDoms t).map (fun d c => ConstIn c d))
        (RawTermDenotes.functional hRaw1 hRaw2)
      simp only [recTyRaw, piDoms_bindRaw_constIn, piDoms, List.map_nil, List.append_nil] at hDoms
      obtain ⟨hP, hD1⟩ := List.append_inj hDoms (by simp [hpLen, hpLen'])
      obtain ⟨_, hD2⟩ := List.append_inj hD1 (by simp [hIsLen, hIsLen'])
      obtain ⟨_, hD3⟩ := List.append_inj hD2 (by simp [hMivLen, hMivLen'])
      have hIdx : iq.1.map (fun q c => ConstIn c q.2) = iq'.1.map (fun q c => ConstIn c q.2) := by
        simpa [List.dropLast_append_of_ne_nil] using congrArg List.dropLast hD3
      exact ⟨iq', List.mem_of_getElem? hIqAt', hP, hIdx⟩
    refine ⟨?_, ?_⟩
    · intro q hq c hc
      obtain ⟨-, -, hP, -⟩ := hDomsAt 0 h0Lt (Is[0]'h0Is) (List.getElem?_eq_getElem h0Is)
      have hMem : (fun c => ConstIn c q.2) ∈ pqs'.map (fun q c => ConstIn c q.2) :=
        hP ▸ List.mem_map_of_mem hq
      obtain ⟨q', hq', hEq⟩ := List.mem_map.mp hMem
      exact hPqs0 q' hq' c (congrFun hEq c ▸ hc)
    · intro iq hiq q hq c hc
      obtain ⟨j, hjIs, rfl⟩ := List.getElem_of_mem hiq
      obtain ⟨iq', hiq', -, hIdx⟩ := hDomsAt j (hIsLen ▸ hjIs) (Is[j]'hjIs) (List.getElem?_eq_getElem hjIs)
      have hMem : (fun c => ConstIn c q.2) ∈ iq'.1.map (fun q c => ConstIn c q.2) :=
        hIdx ▸ List.mem_map_of_mem hq
      obtain ⟨q', hq', hEq⟩ := List.mem_map.mp hMem
      exact hIs0 iq' hiq' q' hq' c (congrFun hEq c ▸ hc)

/-- Extracts `K` on a constructor's field domains, result indices, IH argument domains, IH indices,
and constructor name directly from `ConstIn` closure of the constructor's minor premise type
(`MinorCert` + `VarOK` matching an entry of `Miv`). -/
theorem minorCert_components_constIn {gs : Option inductive.Gadgets} {np : Nat}
    {inds : List inductive.Ind} {levels : List U32}
    {pqs mqs oqs fqs : List (U32 × RawTerm)} {shs : List (Option (RawTerm × Nat))}
    {w : List (RecRaw × (U32 × RawTerm))} {zq mq : U32 × RawTerm}
    {rbF : RawTerm} {ctorName : U32} {K : U32 → Prop}
    (hw : MinorWalk gs np inds levels pqs mqs oqs fqs shs w)
    (hzq : zq.2 = bindRaw false fqs (bindRaw false (w.map Prod.snd)
      (.app (((RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop np).foldl .app
          (.free mq.1))
        ((fqs.map fun q => RawTerm.free q.1).foldl .app
          ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const ctorName levels))))))
    (hK : ∀ c, ConstIn c zq.2 → K c) :
    (∀ fq ∈ fqs, ∀ c, ConstIn c fq.2 → K c) ∧
    (∀ ri ∈ (RawTerm.spine (rbF.substBlock (fqs.map fun q => RawTerm.free q.1) 0)).2.drop np,
      ∀ c, ConstIn c ri → K c) ∧
    (∀ entry ∈ w,
      (∀ aq ∈ entry.1.2.2.2, ∀ c, ConstIn c aq.2 → K c) ∧
      (∀ ix ∈ entry.1.2.2.1, ∀ c, ConstIn c ix → K c)) ∧
    K ctorName := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro fq hfq c hc
    exact hK c (hzq ▸ constIn_bindRaw.mpr (.inl ⟨fq, hfq, hc⟩))
  · intro ri hri c hc
    exact hK c (hzq ▸ constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inr
      (.inl (constIn_foldl_app.mpr (.inr ⟨ri, hri, hc⟩)))))))
  · intro entry hentry
    have hIHeq : ∃ (mq' : U32 × RawTerm),
        entry.2.2 = bindRaw false entry.1.2.2.2
          (.app (entry.1.2.2.1.foldl .app (.free mq'.1))
            ((entry.1.2.2.2.map fun q => RawTerm.free q.1).foldl .app (.free entry.1.1.1))) := by
      clear hzq hK
      induction hw with
      | nil => cases hentry
      | skip _ ih => exact ih hentry
      | recur hr _ ih =>
        rcases List.mem_cons.mp hentry with rfl | hmem
        · obtain ⟨hreq, _, _, _, mq', _, _, _, _, _, _, _, _, _, hihEq⟩ := hr
          exact ⟨mq', by simpa only [hreq] using hihEq⟩
        · exact ih hmem
    obtain ⟨mq', hIHeq⟩ := hIHeq
    have hIHK : ∀ c, ConstIn c entry.2.2 → K c := fun c hc =>
      hK c (hzq ▸ constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inl
        ⟨entry.2, List.mem_map_of_mem hentry, hc⟩))))
    exact ⟨fun aq haq c hc => hIHK c (hIHeq ▸ constIn_bindRaw.mpr (.inl ⟨aq, haq, hc⟩)),
      fun ix hix c hc => hIHK c (hIHeq ▸ constIn_bindRaw.mpr (.inr
        (.inl (constIn_foldl_app.mpr (.inr ⟨ix, hix, hc⟩)))))⟩
  · exact hK ctorName (hzq ▸ constIn_bindRaw.mpr (.inr (constIn_bindRaw.mpr (.inr
      (.inr (constIn_foldl_app.mpr (.inl (constIn_foldl_app.mpr (.inl rfl)))))))))

end Layered.Check

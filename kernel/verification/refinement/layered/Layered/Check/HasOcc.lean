import Layered.Check.Uniform
import Layered.Check.EnvInsert
import Layered.Check.NativeMatches

/-!
# Occurrences of a Block's Types

`inductive::has_occ` walks a term for a constant or projection owner among
`names`, or a literal whose support names meet them (lab/ideas/kernel-soundness/inductive-admission.md §5). A
walk from an empty visited set reports an occurrence exactly when one of the decoded roots has one.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- An occurrence of `names` in a term: a constant or projection owner in `names`, or a literal
whose support meets them. -/
inductive Occ (names : List U32) (natOcc strOcc : Prop) : RawTerm → Prop where
  | const {n : U32} {us : List U32} : n ∈ names → Occ names natOcc strOcc (.const n us)
  | projOwner {n i : U32} {s : RawTerm} : n ∈ names → Occ names natOcc strOcc (.proj n i s)
  | natLit {k : Nat} : natOcc → Occ names natOcc strOcc (.natLit k)
  | strLit {s : String} : strOcc → Occ names natOcc strOcc (.strLit s)
  | appF {f a : RawTerm} : Occ names natOcc strOcc f → Occ names natOcc strOcc (.app f a)
  | appA {f a : RawTerm} : Occ names natOcc strOcc a → Occ names natOcc strOcc (.app f a)
  | lamT {t b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.lam t b)
  | lamB {t b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.lam t b)
  | piT {t b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.pi t b)
  | piB {t b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.pi t b)
  | letT {t v b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.letE t v b)
  | letV {t v b : RawTerm} : Occ names natOcc strOcc v → Occ names natOcc strOcc (.letE t v b)
  | letB {t v b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.letE t v b)
  | projS {n i : U32} {s : RawTerm} : Occ names natOcc strOcc s → Occ names natOcc strOcc (.proj n i s)

/-- A node that is not itself an occurrence. -/
def NodeClean (names : List U32) (natClean strClean : Prop) : expr_ast.Node → Prop
  | .Const n _ => n ∉ names
  | .Proj n _ _ => n ∉ names
  | .Nat _ => natClean
  | .Str _ => strClean
  | _ => True

/-- A set of clean nodes closed under children. -/
def ClosedClean (N : Nat → Option expr_ast.Node) (clean : expr_ast.Node → Prop) (F : U32 → Prop) : Prop :=
  ∀ x, F x → ∃ n, N x.val = some n ∧ clean n ∧ ∀ c ∈ nodeChildren n, F c

theorem closedClean_no_occ {N : Nat → Option expr_ast.Node} {names : List U32} {natOcc strOcc : Prop}
    {F : U32 → Prop} (hF : ClosedClean N (NodeClean names (¬ natOcc) (¬ strOcc)) F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes N x raw → F x → ¬ Occ names natOcc strOcc raw := by
  intro x raw hr
  induction hr with
  | bound hc => intro _ ho; cases ho
  | free hc => intro _ ho; cases ho
  | sort hc => intro _ ho; cases ho
  | const hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | const h => exact hcl h
  | app hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | appF h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | appA h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | lam hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | lamT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | lamB h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | pi hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | piT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | piB h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | letT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | letV h => exact ih2 (hch _ (by simp [nodeChildren])) h
    | letB h => exact ih3 (hch _ (by simp [nodeChildren])) h
  | proj hc _ ih =>
    intro hx ho
    obtain ⟨n, hn, hcl, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | projOwner h => exact hcl h
    | projS h => exact ih (hch _ (by simp [nodeChildren])) h
  | natLit hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | natLit h => exact hcl h
  | strLit hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | strLit h => exact hcl h

theorem contains_val {names : Slice U32} {x : U32} {b : Bool}
    (h : core.slice.Slice.contains core.cmp.PartialEqU32 names x = Result.ok b) : b = decide (x ∈ names.val) := by
  rw [Leap.Refinement.Levels.slice_contains_u32_spec] at h
  exact (Result.ok_injective h).symm

/-- The walk's invariant: every seen node is clean and its children are seen or still to visit. -/
def WalkOK (N : Nat → Option expr_ast.Node) (clean : expr_ast.Node → Prop)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, N x.val = some n ∧ clean n ∧ ∀ c ∈ nodeChildren n, SetMem seen c ∨ c ∈ todo

theorem vec_pop_spec {v v' : alloc.vec.Vec U32} {o : Option U32}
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

private theorem occ_children {nodes : Nat → Option expr_ast.Node}
    {names : List U32} {natOcc strOcc : Prop} {e : U32} {raw : RawTerm}
    {nd : expr_ast.Node} (den : RawTermDenotes nodes e raw) (cell : nodes e.val = some nd)
    (miss : ¬ Occ names natOcc strOcc raw) :
    NodeClean names (¬ natOcc) (¬ strOcc) nd ∧
    ∀ x ∈ nodeChildren nd, ∀ r, RawTermDenotes nodes x r → ¬ Occ names natOcc strOcc r := by
  cases den with
  | bound h | free h | sort h => rw [h] at cell; cases cell; simp [NodeClean, nodeChildren]
  | const h =>
    rw [h] at cell; cases cell
    exact ⟨fun hm => miss (.const hm), by simp [nodeChildren]⟩
  | natLit h =>
    rw [h] at cell; cases cell
    exact ⟨fun hm => miss (.natLit hm), by simp [nodeChildren]⟩
  | strLit h =>
    rw [h] at cell; cases cell
    exact ⟨fun hm => miss (.strLit hm), by simp [nodeChildren]⟩
  | proj h d =>
    rw [h] at cell; cases cell
    refine ⟨fun hm => miss (.projOwner hm), ?_⟩
    intro x hx r hr occ
    obtain rfl := List.mem_singleton.mp hx
    exact miss (.projS (hr.functional d ▸ occ))
  | app h da db | lam h da db | pi h da db =>
    rw [h] at cell; cases cell
    refine ⟨trivial, ?_⟩
    intro x hx r hr occ
    simp [nodeChildren] at hx
    rcases hx with rfl | rfl
    · rw [hr.functional da] at occ
      apply miss; first | exact .appF occ | exact .lamT occ | exact .piT occ
    · rw [hr.functional db] at occ
      apply miss; first | exact .appA occ | exact .lamB occ | exact .piB occ
  | letE h da db dc =>
    rw [h] at cell; cases cell
    refine ⟨trivial, ?_⟩
    intro x hx r hr occ
    simp [nodeChildren] at hx
    rcases hx with rfl | rfl | rfl
    · exact miss (.letT (hr.functional da ▸ occ))
    · exact miss (.letV (hr.functional db ▸ occ))
    · exact miss (.letB (hr.functional dc ▸ occ))

/-- The walk of `inductive::has_occ`. Every handle still to visit denotes a term: `view_node` reads a
`Const`/`Nat`/`Str` tag without decoding its payload, so a `TermStoreWF` store alone does not make each
visited leaf a `termCell`. The root's denotation supplies it, and each child's comes from its parent's. -/
private theorem has_occ_loop_ok {names : Slice U32} {t : term.Terms} {natLit strLit : Bool}
    (hwf : TermStoreWF t.scope) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Bool × alloc.vec.Vec U32 ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.has_occ_walk_loop names todo t seen natLit strLit = Result.ok out →
      (∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw ∧
        (out.1 = true → ¬ Occ names.val (natLit = true) (strLit = true) raw)) →
      WalkOK (termCell t.scope) (NodeClean names.val (¬ natLit = true) (¬ strLit = true))
        seen todo.val →
      out.1 = false ∧ ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell t.scope) (NodeClean names.val (¬ natLit = true) (¬ strLit = true)) F := by
  partial_induct inductive.has_occ_walk_loop
  intro loop ih todo seen out h hden hinv
  beta_reduce at h
  peel h as ⟨p, hpop⟩
  obtain ⟨o, todo1⟩ := p
  rcases vec_pop_spec hpop with ⟨rfl, hnil⟩ | ⟨e, rfl, hsplit⟩
  · cases Result.ok_injective h
    refine ⟨rfl, SetMem seen, fun _ h => h, by simp [hnil], fun x hx => ?_⟩
    obtain ⟨n, hn, hc, hch⟩ := hinv x hx
    exact ⟨n, hn, hc, fun c hc' => by simpa [hnil] using hch c hc'⟩
  peel h as ⟨p, hins⟩
  obtain ⟨b, seen1⟩ := p
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, hbf, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
  have he1 : SetMem seen1 e := (hmem e).mpr (.inl rfl)
  have he : e ∈ todo.val := by simp [hsplit]
  have hden1 : ∀ x ∈ todo1.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw ∧
      (out.1 = true → ¬ Occ names.val (natLit = true) (strLit = true) raw) :=
    fun x hx => hden x (hsplit ▸ List.mem_append_left _ hx)
  obtain ⟨raw, hraw, miss⟩ := hden e he
  obtain ⟨n, hcell, hchildren⟩ := rawDenotes_children hraw
  have below := fun eq => occ_children hraw hcell (miss eq)
  let clean := NodeClean names.val (¬ natLit = true) (¬ strLit = true)
  have finish (todo2 : alloc.vec.Vec U32) (extra : List U32)
      (hl : loop todo2 seen1 = ok out) (hv : todo2.val = todo1.val ++ extra)
      (hextra : ∀ x ∈ extra, ∃ raw, RawTermDenotes (termCell t.scope) x raw ∧
        (out.1 = true → ¬ Occ names.val (natLit = true) (strLit = true) raw))
      (hnew : SetMem seen e ∨ (clean n ∧ ∀ c ∈ nodeChildren n, c ∈ extra)) :
      out.1 = false ∧ ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell t.scope) clean F := by
    have hden2 : ∀ x ∈ todo2.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw ∧
        (out.1 = true → ¬ Occ names.val (natLit = true) (strLit = true) raw) := by
      intro x hx
      rw [hv, List.mem_append] at hx
      exact hx.elim (hden1 x) (hextra x)
    have hold : ∀ x, SetMem seen x → ∃ m, termCell t.scope x.val = some m ∧ clean m ∧
        ∀ c ∈ nodeChildren m, SetMem seen1 c ∨ c ∈ todo2.val := by
      intro x hx
      obtain ⟨m, hm, hc, hch⟩ := hinv x hx
      refine ⟨m, hm, hc, fun c hc' => ?_⟩
      rcases hch c hc' with hc' | hc'
      · exact .inl ((hmem c).mpr (.inr hc'))
      · rw [hsplit, List.mem_append, List.mem_singleton] at hc'
        rcases hc' with htail | rfl
        · exact .inr (hv ▸ List.mem_append_left _ htail)
        · exact .inl he1
    have hwalk : WalkOK (termCell t.scope) clean seen1 todo2.val := by
      intro x hx
      rcases (hmem x).mp hx with rfl | hx
      · rcases hnew with hold' | ⟨hc, hch⟩
        · exact hold _ hold'
        · exact ⟨n, hcell, hc, fun c hc' => .inr (hv ▸ List.mem_append_right _ (hch c hc'))⟩
      · exact hold x hx
    obtain ⟨hr, F, hF1, hF2, hF3⟩ := ih _ _ _ hl hden2 hwalk
    refine ⟨hr, F, fun x hx => hF1 x ((hmem x).mpr (.inr hx)), fun x hx => ?_, hF3⟩
    rw [hsplit, List.mem_append, List.mem_singleton] at hx
    rcases hx with htail | rfl
    · exact hF2 x (hv ▸ List.mem_append_left _ htail)
    · exact hF1 _ he1
  have visit (todo2 : alloc.vec.Vec U32) (hl : loop todo2 seen1 = ok out)
      (hv : todo2.val = todo1.val ++ nodeChildren n) (hc : clean n) :=
    finish todo2 _ hl hv (by
      intro x hx
      obtain ⟨r, hr⟩ := hchildren x hx
      exact ⟨r, hr, fun eq => (below eq).2 x hx r hr⟩) (.inr ⟨hc, fun _ h => h⟩)
  by_cases hb : b = true
  · simp only [hb, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    peel h as ⟨nv, hview⟩
    have hnode := view_node_cell hwf.packed hwf.extra hview hcell
    cases nv with
    | App a b | Lam a b | Pi a b =>
      subst n
      peel h as ⟨todo2, hpA⟩
      peel h as ⟨todo3, hpB⟩
      exact visit todo3 h (by rw [Layered.Nbe.vec_push hpB, Layered.Nbe.vec_push hpA, List.append_assoc]; rfl) trivial
    | Let a b c =>
      subst n
      peel h as ⟨todo2, hpA⟩
      peel h as ⟨todo3, hpB⟩
      peel h as ⟨todo4, hpC⟩
      exact visit todo4 h (by
        rw [Layered.Nbe.vec_push hpC, Layered.Nbe.vec_push hpB, Layered.Nbe.vec_push hpA]
        simp only [List.append_assoc, nodeChildren, List.singleton_append]
        rfl) trivial
    | Proj owner i a =>
      subst n
      peel h as ⟨found, hfound⟩
      by_cases hp : found = true
      · simp only [hp, ↓reduceIte, bind_ok] at h
        cases Result.ok_injective h
        exact absurd (of_decide_eq_true ((contains_val hfound).symm.trans hp)) (below rfl).1
      · rw [ite_eq_right hp] at h
        peel h as ⟨todo2, hpA⟩
        have hclean : owner ∉ names.val := by
          rw [contains_val hfound] at hp
          exact fun hm => hp (decide_eq_true hm)
        exact visit todo2 h (Layered.Nbe.vec_push hpA) hclean
    | Const owner empty =>
      obtain ⟨_, _, us, _, _, _, rfl, _⟩ := hnode
      peel h as ⟨found, hfound⟩
      by_cases hp : found = true
      · simp only [hp, ↓reduceIte, bind_ok] at h
        cases Result.ok_injective h
        exact absurd (of_decide_eq_true ((contains_val hfound).symm.trans hp)) (below rfl).1
      · rw [ite_eq_right hp] at h
        unwind h
        have hclean : owner ∉ names.val := by
          rw [contains_val hfound] at hp
          exact fun hm => hp (decide_eq_true hm)
        exact visit todo1 h (List.append_nil _).symm hclean
    | Nat =>
      obtain ⟨literal, rfl⟩ := hnode
      by_cases hp : natLit = true
      · simp only [hp, ↓reduceIte, bind_ok] at h
        cases Result.ok_injective h
        exact absurd hp (below rfl).1
      · rw [ite_eq_right hp] at h
        unwind h
        exact visit todo1 h (List.append_nil _).symm hp
    | Str =>
      obtain ⟨literal, rfl⟩ := hnode
      by_cases hp : strLit = true
      · simp only [hp, ↓reduceIte, bind_ok] at h
        cases Result.ok_injective h
        exact absurd hp (below rfl).1
      · rw [ite_eq_right hp] at h
        unwind h
        exact visit todo1 h (List.append_nil _).symm hp
    | Bound _ | Free _ | «Sort» _ =>
      subst n
      unwind h
      exact visit todo1 h (List.append_nil _).symm trivial
  · simp only [hb] at h
    exact finish todo1 [] h (by simp) (by simp) (.inl (hbf (by simpa using hb)))

private theorem has_occ_walk_spec {t : term.Terms} {ev : env.Environment} {names : Slice U32}
    {todo : alloc.vec.Vec U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : Bool × alloc.vec.Vec U32 ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hwf : TermStoreWF t.scope)
    (hs : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
      U32 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok seen)
    (h : inductive.has_occ_walk t ev todo seen names = Result.ok out)
    (den : ∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw ∧
      (out.1 = true → ¬ Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
      (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) raw)) :
    out.1 = false ∧ ∀ x ∈ todo.val, ∀ raw, RawTermDenotes (termCell t.scope) x raw → ¬ Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
      (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) raw := by
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
    unwind hs
    cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty]
  unfold inductive.has_occ_walk at h
  simp only [lift, bind_ok] at h
  peel h as ⟨natLit, hnat⟩
  peel h as ⟨strLit, hstr⟩
  simp only [hnat, hstr, Result.ok.injEq] at den ⊢
  obtain ⟨hr, F, _, hF, hclean⟩ := has_occ_loop_ok hwf _ _ _ h den (fun x hx => absurd hx (hnone x))
  exact ⟨hr, fun x hx _ hx' => closedClean_no_occ hclean hx' (hF x hx)⟩

/-- A walk from an empty visited set that returns false rules out an occurrence in every decoded root. -/
theorem has_occ_walk_false {t : term.Terms} {ev : env.Environment} {names : Slice U32}
    {todo : alloc.vec.Vec U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : Bool × alloc.vec.Vec U32 ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hwf : TermStoreWF t.scope)
    (hs : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
      U32 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok seen)
    (h : inductive.has_occ_walk t ev todo seen names = Result.ok out)
    (hb : out.1 = false)
    (hden : ∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw)
    {e : U32} (he : e ∈ todo.val) {raw : RawTerm} (hr : RawTermDenotes (termCell t.scope) e raw) :
    ¬ Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
      (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) raw := by
  exact (has_occ_walk_spec hwf hs h (by
    intro x hx
    obtain ⟨r, hr⟩ := hden x hx
    exact ⟨r, hr, by simp [hb]⟩)).2 e he raw hr

/-- A successful occurrence search witnesses a supporting name in one of the decoded roots. -/
theorem has_occ_walk_true {t : term.Terms} {ev : env.Environment} {names : Slice U32}
    {todo : alloc.vec.Vec U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : Bool × alloc.vec.Vec U32 ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hwf : TermStoreWF t.scope)
    (hs : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
      U32 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = Result.ok seen)
    (h : inductive.has_occ_walk t ev todo seen names = Result.ok out)
    (hb : out.1 = true)
    (hden : ∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw) :
    ∃ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw ∧
      Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) raw := by
  by_contra miss
  have f := has_occ_walk_spec hwf hs h (by
    intro x hx
    obtain ⟨r, hr⟩ := hden x hx
    exact ⟨r, hr, fun _ occ => miss ⟨x, hx, r, hr, occ⟩⟩)
  exact Bool.noConfusion (hb.symm.trans f.1)

/-- `inductive::has_occ`: a walk that finds no occurrence of `names`
certifies that the decoded term has none. -/
theorem has_occ_false {t : term.Terms} {ev : env.Environment} {e : U32}
    {names : Slice U32} {raw : RawTerm}
    (hwf : TermStoreWF t.scope)
    (hr : RawTermDenotes (termCell t.scope) e raw)
    (h : inductive.has_occ t ev e names = Result.ok false) :
    ¬ Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
      (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) raw := by
  unfold inductive.has_occ at h
  simp only [lift, bind_ok] at h
  peel h as ⟨seen, hs⟩
  peel h as ⟨p, hwlk⟩
  obtain ⟨b, todo', seen'⟩ := p
  have hb : b = false := Result.ok_injective h
  exact has_occ_walk_false hwf hs hwlk hb (by
    intro x hx
    change x ∈ [e] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨raw, hr⟩) (List.mem_singleton_self e) hr


end Layered.Check

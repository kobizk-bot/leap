import Model.ProofParts
import Layered.Stateful.Rep
import Layered.Check.SameTerm
import Layered.Check.MapJournal
import Layered.Check.Uniform
import Layered.Check.GenerateInner
import Layered.Check.Iter
import Layered.Check.VerifyRecs
import Layered.Check.IntoDecl
import Layered.Session.Spelling

/-!
# Structural DAG equality (`declaration/identical.rs`) soundness layer

Defines the bisimulation invariant `EqualInv` on `declaration.identical.Equal` and establishes
soundness of `Equal.{default, level, expr, signature}`, `hints_equal`, `Fingerprints.expr`
handle validity, and the per-declaration helpers `identical_constructor`, `identical_type`,
`identical_block`, and `identical_mutual_definitions`.

Crucially, `Equal.level` and `Equal.expr` short-circuit on `a == b` without checking arena bounds
(`identical.rs:20, 48`). `EqualInv` therefore proves conditional denotation transfer
(`DenotesLevel s b u → DenotesLevel s a u`, `DenotesTerm s b tm → DenotesTerm s a tm`) from the
already-installed right-hand side `old` (certified by `RepRows`), avoiding any false statement on
out-of-range handles.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

open scoped Model.ProofParts

/-! ### 1. Bisimulation invariant on `declaration.identical.Equal` -/

/-- One-step bisimulation obligation for a memoized level pair `(a, b)` in `Equal.levels`. -/
def LevelPairOK (t : term.Terms) (SL : U32 → U32 → Prop) (a b : U32) : Prop :=
  a = b ∨
  ∃ ua ub, arenaCell t.u.levels a.val = some ua ∧ arenaCell t.u.levels b.val = some ub ∧
    match ua, ub with
    | .Zero, .Zero => True
    | .Param pa, .Param pb => pa = pb
    | .Succ a₁, .Succ b₁ => a₁ = b₁ ∨ SL a₁ b₁
    | .Max a₁ a₂, .Max b₁ b₂ => (a₁ = b₁ ∨ SL a₁ b₁) ∧ (a₂ = b₂ ∨ SL a₂ b₂)
    | .IMax a₁ a₂, .IMax b₁ b₂ => (a₁ = b₁ ∨ SL a₁ b₁) ∧ (a₂ = b₂ ∨ SL a₂ b₂)
    | _, _ => False

/-- One-step bisimulation obligation for a memoized expression pair `(a, b)` in `Equal.exprs`. -/
def ExprPairOK (t : term.Terms) (SL SE : U32 → U32 → Prop) (a b : U32) : Prop :=
  a = b ∨
  ∃ na nb, termCell t.scope a.val = some na ∧ termCell t.scope b.val = some nb ∧
    match na, nb with
    | .Bound i, .Bound j => i = j
    | .Free i, .Free j => i = j
    | .«Sort» la, .«Sort» lb => la = lb ∨ SL la lb
    | .Const ca usa, .Const cb usb =>
        ca = cb ∧
        List.Forall₂ (fun x y => x = y ∨ SL x y) (UniverseArgs.toList usa) (UniverseArgs.toList usb)
    | .App a₁ a₂, .App b₁ b₂ => (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂)
    | .Lam a₁ a₂, .Lam b₁ b₂ => (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂)
    | .Pi a₁ a₂, .Pi b₁ b₂ => (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂)
    | .Let a₁ a₂ a₃, .Let b₁ b₂ b₃ =>
        (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂) ∧ (a₃ = b₃ ∨ SE a₃ b₃)
    | .Proj ca ia a₁, .Proj cb ib b₁ =>
        ca = cb ∧ ia = ib ∧ (a₁ = b₁ ∨ SE a₁ b₁)
    | .Nat va, .Nat vb => va.val = vb.val
    | .Str sa, .Str sb => sa = sb
    | _, _ => False

/-- `EqualInv t eq`: the memo tables `eq.levels` and `eq.exprs` form a closed structural
bisimulation over `t`'s level and term arenas. -/
def EqualInv (t : term.Terms) (eq : declaration.identical.Equal) : Prop :=
  let SL : U32 → U32 → Prop := fun a b => SetMem eq.levels (a, b)
  let SE : U32 → U32 → Prop := fun a b => SetMem eq.exprs (a, b)
  (∀ a b, SL a b → LevelPairOK t SL a b) ∧
  (∀ a b, SE a b → ExprPairOK t SL SE a b)

theorem LevelPairOK.mono {t : term.Terms} {SL SL' : U32 → U32 → Prop}
    (hsub : ∀ x y, SL x y → SL' x y) {a b : U32} (h : LevelPairOK t SL a b) :
    LevelPairOK t SL' a b := by
  rcases h with rfl | ⟨ua, ub, ha, hb, hm⟩
  · exact .inl rfl
  · refine .inr ⟨ua, ub, ha, hb, ?_⟩
    cases ua <;> cases ub <;> simp only at hm ⊢
    all_goals first
      | exact hm
      | exact hm.imp id (hsub _ _)
      | exact ⟨hm.1.imp id (hsub _ _), hm.2.imp id (hsub _ _)⟩

theorem ExprPairOK.mono {t : term.Terms} {SL SL' SE SE' : U32 → U32 → Prop}
    (hL : ∀ x y, SL x y → SL' x y) (hE : ∀ x y, SE x y → SE' x y) {a b : U32}
    (h : ExprPairOK t SL SE a b) : ExprPairOK t SL' SE' a b := by
  rcases h with rfl | ⟨na, nb, ha, hb, hm⟩
  · exact .inl rfl
  · refine .inr ⟨na, nb, ha, hb, ?_⟩
    cases na <;> cases nb <;> simp only at hm ⊢
    all_goals first
      | exact hm
      | exact hm.imp id (hL _ _)
      | exact ⟨hm.1, hm.2.imp fun _ _ hx => hx.imp id (hL _ _)⟩
      | exact ⟨hm.1.imp id (hE _ _), hm.2.imp id (hE _ _)⟩
      | exact ⟨hm.1.imp id (hE _ _), hm.2.1.imp id (hE _ _), hm.2.2.imp id (hE _ _)⟩
      | exact ⟨hm.1, hm.2.1, hm.2.2.imp id (hE _ _)⟩

/-- Every pair `(a, b)` certified by `EqualInv` transfers `DenotesLevel` from `b` to `a`. -/
theorem EqualInv.denotesLevel {s : parse.Input} {eq : declaration.identical.Equal}
    (hinv : EqualInv s.t eq) {b : U32} {u : Model.ULevel} (hb : DenotesLevel s b u) :
    ∀ a, (a = b ∨ SetMem eq.levels (a, b)) → DenotesLevel s a u := by
  induction hb with
  | zero hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .zero hcb
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .zero hcb
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .zero ha
  | param hcb hnm =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .param hcb hnm
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .param hcb hnm
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        subst hm
        exact .param ha hnm
  | succ hcb _ ih =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .succ hcb (ih _ (.inl rfl))
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .succ hcb (ih _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .succ ha (ih _ hm)
  | max hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .max hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .max hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .max ha (ih1 _ hm.1) (ih2 _ hm.2)
  | imax hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .imax hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .imax hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .imax ha (ih1 _ hm.1) (ih2 _ hm.2)

private theorem forall₂_denotesLevel_of_equalInv {s : parse.Input} {eq : declaration.identical.Equal}
    (hinv : EqualInv s.t eq) :
    ∀ {xs ys : List U32} {ls : List Model.ULevel},
      List.Forall₂ (fun x y => x = y ∨ SetMem eq.levels (x, y)) xs ys →
      List.Forall₂ (DenotesLevel s) ys ls →
      List.Forall₂ (DenotesLevel s) xs ls
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hxy htl, .cons hy hls =>
      .cons (hinv.denotesLevel hy _ hxy) (forall₂_denotesLevel_of_equalInv hinv htl hls)

/-- Every pair `(a, b)` certified by `EqualInv` transfers `DenotesTerm` from `b` to `a`. -/
theorem EqualInv.denotesTerm {s : parse.Input} {eq : declaration.identical.Equal}
    (hinv : EqualInv s.t eq) {b : U32} {tm : Model.Term} (hb : DenotesTerm s b tm) :
    ∀ a, (a = b ∨ SetMem eq.exprs (a, b)) → DenotesTerm s a tm := by
  induction hb with
  | bound hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .bound hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .bound hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        subst hm; exact .bound ha
  | free hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .free hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .free hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        subst hm; exact .free ha
  | sort hcb hl =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .sort hcb hl
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .sort hcb hl
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .sort ha (hinv.denotesLevel hl _ hm)
  | const hcb hnm hls =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .const hcb hnm hls
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .const hcb hnm hls
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        obtain ⟨rfl, hus⟩ := hm
        exact .const ha hnm (forall₂_denotesLevel_of_equalInv hinv hus hls)
  | app hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .app hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .app hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .app ha (ih1 _ hm.1) (ih2 _ hm.2)
  | lam hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .lam hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .lam hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .lam ha (ih1 _ hm.1) (ih2 _ hm.2)
  | pi hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .pi hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .pi hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .pi ha (ih1 _ hm.1) (ih2 _ hm.2)
  | letE hcb _ _ _ ih1 ih2 ih3 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .letE hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl)) (ih3 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .letE hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl)) (ih3 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .letE ha (ih1 _ hm.1) (ih2 _ hm.2.1) (ih3 _ hm.2.2)
  | proj hcb hnm _ ih =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .proj hcb hnm (ih _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .proj hcb hnm (ih _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        obtain ⟨rfl, rfl, hsub⟩ := hm
        exact .proj ha hnm (ih _ hsub)
  | natLit hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .natLit hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .natLit hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        rw [← hm]; exact .natLit ha
  | strLit hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .strLit hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .strLit hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        subst hm; exact .strLit ha

/-! ### 2. `Equal.{default, level, expr, signature}`, `hints_equal`, and `Fingerprints.expr` -/

/-- `Equal::default` starts with empty memo sets, satisfying `EqualInv`. -/
theorem equal_default_inv {t : term.Terms} {eq : declaration.identical.Equal}
    (hcall : declaration.identical.Equal.Insts.CoreDefaultDefault.default = .ok eq) :
    EqualInv t eq := by
  unfold declaration.identical.Equal.Insts.CoreDefaultDefault.default at hcall
  obtain ⟨hs1, h1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hs2, h2, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default at h1 h2
  obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h1
  obtain ⟨m2, hm2, h2⟩ := bind_eq_ok h2
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hm1 hm2
  obtain ⟨_, -, hm1⟩ := bind_eq_ok hm1
  obtain ⟨_, -, hm2⟩ := bind_eq_ok hm2
  cases Result.ok_injective hm1
  cases Result.ok_injective hm2
  exact ⟨fun _ _ hm => by simp [SetMem, KernelModel.FiniteMap.empty] at hm,
    fun _ _ hm => by simp [SetMem, KernelModel.FiniteMap.empty] at hm⟩

private abbrev EqualPairs := std.collections.hash.set.HashSet (U32 × U32)
  rustc_hash.FxBuildHasher alloc.alloc.Global

private structure PairWalk (todo : List (U32 × U32)) (before after : EqualPairs)
    (certified : (U32 × U32) → Prop) : Prop where
  mono : ∀ p, SetMem before p → SetMem after p
  settled : ∀ p ∈ todo, p.1 = p.2 ∨ SetMem after p
  checked : ∀ p, SetMem after p → SetMem before p ∨ certified p

private theorem PairWalk.done (s : EqualPairs) (certified : (U32 × U32) → Prop) :
    PairWalk [] s s certified :=
  ⟨fun _ h => h, by simp, fun _ h => .inl h⟩

private theorem PairWalk.skip {todo : List (U32 × U32)} {p : U32 × U32}
    {before after : EqualPairs} {certified : (U32 × U32) → Prop}
    (walk : PairWalk todo before after certified) (eq : p.1 = p.2) :
    PairWalk (todo ++ [p]) before after certified := by
  refine ⟨walk.mono, fun q hq => ?_, walk.checked⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact walk.settled q hq
  · rw [List.mem_singleton] at hq
    subst q
    exact .inl eq

private theorem PairWalk.visit {rest work : List (U32 × U32)} {p : U32 × U32}
    {before pending after : EqualPairs} {certified : (U32 × U32) → Prop}
    (walk : PairWalk work pending after certified)
    (inserted : ∀ q, SetMem pending q ↔ q = p ∨ SetMem before q)
    (kept : ∀ q ∈ rest, q ∈ work)
    (current : SetMem before p ∨ certified p) :
    PairWalk (rest ++ [p]) before after certified := by
  refine ⟨fun q hq => walk.mono q ((inserted q).mpr (.inr hq)), fun q hq => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact walk.settled q (kept q hq)
    · rw [List.mem_singleton] at hq
      subst q
      exact .inr (walk.mono p ((inserted p).mpr (.inl rfl)))
  · rcases walk.checked q hq with hold | hnew
    · rcases (inserted q).mp hold with rfl | hold
      · exact current
      · exact .inl hold
    · exact .inr hnew

private theorem pop_none {α : Type} {v v' : alloc.vec.Vec α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (none, v')) : v.val = [] := by
  simpa only [List.getLast?_eq_none_iff] using (vec_pop_last h).2.symm

/-- When `Vec::pop` returns `some x`, the original vector equals the remaining vector followed by `[x]`. -/
theorem pop_some {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some x, v')) : v.val = v'.val ++ [x] := by
  obtain ⟨rest, hl⟩ := vec_pop_last h
  rw [rest]
  exact (List.dropLast_append_getLast? x (by rw [← hl]; simp)).symm

private theorem pair_push {todo next : alloc.vec.Vec (U32 × U32)} {p : U32 × U32}
    (h : alloc.vec.Vec.push todo p = .ok next) : next.val = todo.val ++ [p] :=
  Leap.Refinement.Models.vec_push_val h

private theorem level_read {a : verified_arena.Arena level_ast.Univ} {u : U32} {nd : level_ast.Univ}
    (h : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord
      a (UScalar.cast .Usize u) = .ok (some nd)) : arenaCell a u.val = some nd := by
  simpa only [U32.cast_Usize_val_eq] using arenaCell_of_try_get h

private theorem equal_level_loop_checked :
    ∀ todo eq (t : term.Terms) a b eq', declaration.identical.Equal.level_loop todo eq t a b = .ok (.inl eq') →
      eq'.exprs = eq.exprs ∧ PairWalk todo.val eq.levels eq'.levels
        (fun p => LevelPairOK t (fun x y => SetMem eq'.levels (x,y)) p.1 p.2) := by
  partial_induct declaration.identical.Equal.level_loop
  intro loop ih todo eq t src dst eq' h
  peel h as ⟨product, hpop⟩
  obtain ⟨next, rest⟩ := product
  cases next with
  | none =>
    cases Result.ok_injective h
    rw [pop_none hpop]
    exact ⟨rfl, .done _ _⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    have hsplit := pop_some hpop
    rw [hsplit]
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    by_cases same : a = b
    · rw [ite_eq_left same] at h
      obtain ⟨he, walk⟩ := ih rest eq t src dst _ h
      exact ⟨he, walk.skip (p := (a,b)) same⟩
    · rw [ite_eq_right same] at h
      peel h as ⟨product, insert⟩
      obtain ⟨fresh, seen⟩ := product
      obtain ⟨_, repeated, inserted⟩ := hashset_insert_mem _ _ _ lawfulEq_pair_u32 insert
      cases fresh with
      | false =>
        simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨he, walk⟩ := ih _ _ _ _ _ _ h
        exact ⟨he, walk.visit inserted (fun _ hq => hq) (.inl (repeated rfl))⟩
      | true =>
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
        peel h as ⟨na, readA⟩
        peel h as ⟨nb, readB⟩
        cases na <;> cases nb <;> unwind h using [pair_push]
        all_goals first
          | (cases Result.ok_injective h)
          | (obtain ⟨he, walk⟩ := ih _ _ _ _ _ _ h
             refine ⟨he, walk.visit inserted ?_ (.inr ?_)⟩
             · intro q hq
               simp only [*, List.mem_append, List.mem_singleton, true_or]
             · refine .inr ⟨_, _, level_read readA, level_read readB, ?_⟩
               first
               | (solve | dsimp only)
               | (dsimp only
                  first
                  | assumption
                  | exact walk.settled (_, _) (by simp only [*, List.mem_append, List.mem_singleton, or_true])
                  | (refine And.intro ?_ ?_ <;>
                     exact walk.settled (_, _) (by simp only [*, List.mem_append, List.mem_singleton, or_true, true_or]))))

private def LevelMemoOK (t : term.Terms) (eq : declaration.identical.Equal) : Prop :=
  ∀ x y, SetMem eq.levels (x, y) → LevelPairOK t (fun a b => SetMem eq.levels (a, b)) x y

private theorem equal_level_memos {t : term.Terms} {eq eq' : declaration.identical.Equal} {a b : U32}
    (hinv : LevelMemoOK t eq)
    (hcall : declaration.identical.Equal.level eq t a b = .ok (true, eq')) :
    LevelMemoOK t eq' ∧ eq'.exprs = eq.exprs ∧
    (∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y)) ∧
    (a = b ∨ SetMem eq'.levels (a, b)) := by
  unfold declaration.identical.Equal.level at hcall
  by_cases same : a = b
  · rw [ite_eq_left same] at hcall
    cases Result.ok_injective hcall
    exact ⟨hinv, rfl, fun _ _ h => h, .inl same⟩
  · simp only [same, ↓reduceIte, lift, bind_ok] at hcall
    peel hcall as ⟨out, hloop⟩
    cases out with
    | inr _ => cases (Prod.mk.inj (Result.ok_injective hcall)).1
    | inl verified =>
      cases Result.ok_injective hcall
      obtain ⟨he, walked⟩ := equal_level_loop_checked _ _ t _ _ _ hloop
      have mono : ∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y) :=
        fun x y h => walked.mono (x,y) h
      refine ⟨?_, he, mono, walked.settled (a,b) (by change (a,b) ∈ [(a,b)]; simp)⟩
      · intro x y h
        rcases walked.checked (x,y) h with old | valid
        · exact (hinv x y old).mono mono
        · exact valid

/-- `Equal.level` returning `true` extends `EqualInv` (monotonically on `eq.levels` while keeping
`eq.exprs` unchanged) and certifies `a = b ∨ SetMem eq'.levels (a, b)`. -/
theorem equal_level_sound {t : term.Terms} {eq eq' : declaration.identical.Equal} {a b : U32}
    (hinv : EqualInv t eq)
    (hcall : declaration.identical.Equal.level eq t a b = .ok (true, eq')) :
    EqualInv t eq' ∧ eq'.exprs = eq.exprs ∧
    (∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y)) ∧
    (a = b ∨ SetMem eq'.levels (a, b)) := by
  obtain ⟨hl, same, grew, pair⟩ := equal_level_memos hinv.1 hcall
  refine ⟨⟨hl, ?_⟩, same, grew, pair⟩
  intro x y h
  rw [same] at h ⊢
  exact (hinv.2 x y h).mono grew (fun _ _ h => h)

private theorem equal_try_view {s : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    (h : scope_backend.Storage.try_view_node s e = .ok (some nv)) :
    scope_backend.Storage.view_node s e = .ok nv := by
  unfold scope_backend.Storage.try_view_node at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, read, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some p =>
    simp only [core.option.Option.map,
      scope_backend.Storage.try_view_node.closure.Insts.CoreOpsFunctionFnOnceTuplePackedNodeNodeView.call_once] at h
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.try_packed_uncached at read
    obtain ⟨len, -, read⟩ := bind_eq_ok read
    split at read
    · cases Result.ok_injective read
    · obtain ⟨er, her, read⟩ := bind_eq_ok read
      obtain ⟨pn, hpn, read⟩ := bind_eq_ok read
      cases Result.ok_injective read
      unfold scope_backend.Storage.view_node scope_backend.Storage.packed_uncached
      simp only [lift, bind_ok]
      rw [her, bind_ok, hpn, bind_ok]
      exact hv

private theorem equal_nat_view {s : scope_backend.Storage} {e : U32}
    (hwp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = .ok .Nat)
    {v : num_bigint.biguint.BigUint} (read : scope_backend.Storage.nat_literal s e = .ok v) :
    termCell s e.val = some (.Nat v) := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  unfold scope_backend.Storage.nat_literal at read
  simp only [lift, bind_ok] at h read
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  rw [hp, bind_ok] at read
  obtain ⟨n, hn, read⟩ := bind_eq_ok read
  cases Result.ok_injective read
  have packed : arenaCell s.packed e.val = some p := by
    simpa only [cast_usize_val] using hwp.arenaCell_of_packed_uncached hp
  have value : arenaCell s.nats p.a.val = some n := by
    simpa only [cast_usize_val] using arenaCell_of_index (a := s.nats) hn
  cases kind : p.kind <;> simp only [kind] at h
  case Nat => simp only [termCell_eq, packed, Option.bind_some, packedTerm, kind, value, alloc.sync.Arc.deref]; rfl
  all_goals unwind h; cases Result.ok_injective h

private theorem equal_str_view {s : scope_backend.Storage} {e : U32}
    (hwp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = .ok .Str)
    {v : Str} (read : scope_backend.Storage.str_literal s e = .ok v) :
    ∃ text, termCell s e.val = some (.Str text) ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (alloc.sync.Arc.deref text) = .ok v := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  unfold scope_backend.Storage.str_literal at read
  simp only [lift, bind_ok] at h read
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  rw [hp, bind_ok] at read
  obtain ⟨text, htext, read⟩ := bind_eq_ok read
  have packed : arenaCell s.packed e.val = some p := by
    simpa only [cast_usize_val] using hwp.arenaCell_of_packed_uncached hp
  have value : arenaCell s.strs p.a.val = some text := by
    simpa only [cast_usize_val] using arenaCell_of_index (a := s.strs) htext
  cases kind : p.kind <;> simp only [kind] at h
  case Str =>
    exact ⟨text, by simp only [termCell_eq, packed, Option.bind_some, packedTerm, kind, value]; rfl, read⟩
  all_goals unwind h; cases Result.ok_injective h

private theorem equal_args_loop {t : term.Terms} {a b : U32}
    {todo : alloc.vec.Vec (U32 × U32)} {a1 b1 a2 b2 : U32} {va vb : scope_backend.NodeView}
    {na nb na1 nb1 : U32} {emptyA emptyB emptyA1 emptyB1 : Bool}
    {us vs : smallvec.SmallVec (Array U32 4#usize) U32}
    (hlen : us.data.val.length = vs.data.val.length) :
    ∀ eq i out,
      declaration.identical.Equal.expr_loop0_loop0 eq t a b todo a1 b1 a2 b2 va vb na emptyA nb emptyB
        na1 emptyA1 nb1 emptyB1 us vs i = .ok (.inr out) →
      LevelMemoOK t eq →
      LevelMemoOK t out ∧ out.exprs = eq.exprs ∧
      (∀ x y, SetMem eq.levels (x, y) → SetMem out.levels (x, y)) ∧
      ∀ j (hu : j < us.data.val.length) (hv : j < vs.data.val.length), i.val ≤ j →
        us.data.val[j] = vs.data.val[j] ∨ SetMem out.levels (us.data.val[j], vs.data.val[j]) := by
  partial_induct declaration.identical.Equal.expr_loop0_loop0
  intro loop ih eq i out h hinv
  simp only [Leap.Refinement.Models.smallvec_len_spec, bind_ok] at h
  by_cases more : i < us.data.len
  · simp only [more, ↓reduceIte] at h
    obtain ⟨x, readU, h⟩ := bind_eq_ok h
    obtain ⟨y, readV, h⟩ := bind_eq_ok h
    obtain ⟨⟨isMatch, mid⟩, level, h⟩ := bind_eq_ok h
    cases isMatch with
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte, lift, bind_ok] at h
      have iu : i.val < us.data.val.length := more
      have iv : i.val < vs.data.val.length := by omega
      have readX := KernelModel.smallvec_index_usize_spec (ArrayT4.Insts.SmallvecArray U32) us i iu
      have readY := KernelModel.smallvec_index_usize_spec (ArrayT4.Insts.SmallvecArray U32) vs i iv
      rw [readU, WP.spec_ok] at readX
      rw [readV, WP.spec_ok] at readY
      obtain ⟨valid, exprs, sub, pair⟩ := equal_level_memos hinv level
      obtain ⟨last, same, grow, pairs⟩ := ih mid _ out h valid
      refine ⟨last, same.trans exprs, fun a b h => grow a b (sub a b h), fun j hu hv start => ?_⟩
      by_cases this : j = i.val
      · subst j
        simpa only [readX, readY] using pair.imp id (grow x y)
      · have step := Leap.Refinement.Models.usize_wrapping_succ_val i iu us.data.property
        exact pairs j hu hv (by omega)
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    refine ⟨hinv, rfl, fun _ _ h => h, ?_⟩
    intro j hu _ start
    have bound : ¬ i.val < us.data.val.length := more
    omega

private theorem equal_args_loop_start {t : term.Terms} {a b : U32}
    {todo : alloc.vec.Vec (U32 × U32)} {a1 b1 a2 b2 : U32} {va vb : scope_backend.NodeView}
    {na nb na1 nb1 : U32} {emptyA emptyB emptyA1 emptyB1 : Bool}
    {us vs : smallvec.SmallVec (Array U32 4#usize) U32} {eq out : declaration.identical.Equal}
    (hlen : us.data.val.length = vs.data.val.length) (hinv : LevelMemoOK t eq)
    (h : declaration.identical.Equal.expr_loop0_loop0 eq t a b todo a1 b1 a2 b2 va vb na emptyA nb emptyB
      na1 emptyA1 nb1 emptyB1 us vs 0#usize = .ok (.inr out)) :
    LevelMemoOK t out ∧ out.exprs = eq.exprs ∧
    (∀ x y, SetMem eq.levels (x, y) → SetMem out.levels (x, y)) ∧
    List.Forall₂ (fun x y => x = y ∨ SetMem out.levels (x, y)) us.data.val vs.data.val := by
  obtain ⟨valid, exprs, grow, pairs⟩ := equal_args_loop hlen _ _ _ h hinv
  exact ⟨valid, exprs, grow, List.forall₂_iff_get.mpr ⟨hlen, fun j hu hv => pairs j hu hv (Nat.zero_le _)⟩⟩


private theorem equal_str_deref_injective {a b : alloc.sync.Arc String} {s : Str}
    (ha : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref a.deref = .ok s)
    (hb : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref b.deref = .ok s) : a = b := by
  exact Option.some.inj ((Layered.Session.strToUTF8_of_bytes (Layered.Session.bv_strOfString ha)).symm.trans
    (Layered.Session.strToUTF8_of_bytes (Layered.Session.bv_strOfString hb)))

/-- The levels are closed throughout the expression walk. Expression child pairs can wait in
    `todo`; the worklist is empty when every memoized pair is certified. -/
private def ExprWalk (t : term.Terms) (todo : List (U32 × U32)) (before after : declaration.identical.Equal) : Prop :=
  LevelMemoOK t after ∧
  (∀ x y, SetMem before.levels (x, y) → SetMem after.levels (x, y)) ∧
  PairWalk todo before.exprs after.exprs
    (fun p => ExprPairOK t (fun x y => SetMem after.levels (x, y))
      (fun x y => SetMem after.exprs (x, y)) p.1 p.2)

local macro "close_equal_pair " h:ident ih:ident wf:ident hinv:ident inserted:ident
    viewA:ident viewB:ident push:ident : tactic => `(tactic| (
    all_goals split at $h:ident
    all_goals subst_vars
    all_goals unwind $h:ident using [$push:ident]
    all_goals first
      | (cases Result.ok_injective $h:ident)
      | (obtain ⟨hl, hm, walk⟩ := $ih:ident _ _ _ _ _ _ $h:ident $wf:ident $hinv:ident
         refine ⟨hl, hm, walk.visit $inserted:ident ?_ (.inr ?_)⟩
         · intro q hq
           simp only [*, List.mem_append, List.mem_singleton, true_or]
         · first
           | refine .inr ⟨_, _, view_node_scalar_cell ($wf:ident).packed $viewA:ident, view_node_scalar_cell ($wf:ident).packed $viewB:ident, ?_⟩
           | refine .inr ⟨_, _, view_node_spec ($wf:ident).packed ($wf:ident).extra $viewA:ident, view_node_spec ($wf:ident).packed ($wf:ident).extra $viewB:ident, ?_⟩
           dsimp only <;> repeat' first
             | assumption
             | exact walk.settled (_, _) (by simp only [*, List.mem_append, List.mem_singleton, or_true, true_or])
             | apply And.intro)))

start_proof equal_expr_loop_checked :
    ∀ todo eq (t : term.Terms) a b eq', declaration.identical.Equal.expr_loop0 todo eq t a b = .ok (.inl eq') →
      TermStoreWF t.scope → LevelMemoOK t eq → ExprWalk t todo.val eq eq' := by
  partial_induct declaration.identical.Equal.expr_loop0
  intro loop ih todo eq t src dst eq' h wf hinv
  peel h as ⟨step, hpop⟩
  obtain ⟨next, rest⟩ := step
  cases next
  case none =>
    cases Result.ok_injective h
    rw [pop_none hpop]
    exact ⟨hinv, fun _ _ h => h, .done _ _⟩
  case' some p =>
    obtain ⟨a, b⟩ := p
    rw [pop_some hpop]
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    by_cases same : a = b
    case pos =>
      rw [ite_eq_left same] at h
      obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf hinv
      exact ⟨hl, hm, walk.skip (p := (a,b)) same⟩
    case' neg =>
      rw [ite_eq_right same] at h
      peel h as ⟨step, insert⟩
      obtain ⟨fresh, seen⟩ := step
      obtain ⟨_, repeated, inserted⟩ := hashset_insert_mem _ _ _ lawfulEq_pair_u32 insert
      cases fresh
      case false =>
        simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf hinv
        exact ⟨hl, hm, walk.visit inserted (fun _ hq => hq) (.inl (repeated rfl))⟩
      case' true =>
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte,
          term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
        obtain ⟨oa, readA, runA⟩ := bind_eq_ok h
        clear h
        obtain ⟨ob, readB, h⟩ := bind_eq_ok runA
        clear runA
        cases oa
        case none => unwind h; cases Result.ok_injective h
        case' some va =>
          cases ob
          case none => unwind h; cases Result.ok_injective h
          case' some vb =>
            have viewA := equal_try_view readA
            have viewB := equal_try_view readB
            clear * - h ih viewA viewB a b eq eq' seen rest inserted wf hinv t va vb
            simp only at h
            cases va <;> simp only at h

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  split at h
  · peel h as ⟨step, compared⟩
    obtain ⟨yes, mid⟩ := step
    cases yes with
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      unwind h
      cases Result.ok_injective h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      unwind h
      obtain ⟨certified, exprs, grew, pair⟩ := equal_level_memos (eq := { eq with exprs := seen }) hinv compared
      obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf certified
      refine ⟨hl, fun x y h => hm x y (grew x y h), ?_⟩
      refine walk.visit (by simpa only [exprs] using inserted) (fun _ hq => hq) (.inr ?_)
      exact .inr ⟨_, _, view_node_scalar_cell wf.packed viewA, view_node_scalar_cell wf.packed viewB, pair.imp id (hm _ _)⟩
  · unwind h
    cases Result.ok_injective h

resume_proof equal_expr_loop_checked := by
  split at h
  · rename_i na ea _ nb eb
    by_cases hn : na = nb
    · subst nb
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      by_cases he : ea = eb
      · subst eb
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases ea with
        | true =>
          simp only [↓reduceIte] at h
          unwind h
          obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf hinv
          exact ⟨hl, hm, walk.visit inserted (fun _ hq => hq) (.inr (.inr
            ⟨_, _, const_view_empty wf.packed viewA, const_view_empty wf.packed viewB, rfl, List.Forall₂.nil⟩))⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          peel h as ⟨us, argsA⟩
          peel h as ⟨vs, argsB⟩
          simp only [Leap.Refinement.Models.smallvec_len_spec, bind_ok] at h
          by_cases len : us.data.len = vs.data.len
          · simp only [len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            peel h as ⟨step, checked⟩
            cases step with
            | inl bad => unwind h; cases Result.ok_injective h
            | inr mid =>
              unwind h
              have leng : us.data.val.length = vs.data.val.length := congrArg UScalar.val len
              obtain ⟨certified, exprs, grew, pairs⟩ :=
                equal_args_loop_start leng (eq := { eq with exprs := seen }) hinv checked
              obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf certified
              obtain ⟨as₁, ca, la⟩ := const_view_args wf viewA argsA
              obtain ⟨as₂, cb, lb⟩ := const_view_args wf viewB argsB
              refine ⟨hl, fun x y h => hm x y (grew x y h), ?_⟩
              refine walk.visit (by simpa only [exprs] using inserted) (fun _ he => he) (.inr ?_)
              refine .inr ⟨_, _, ca, cb, rfl, ?_⟩
              rw [la, lb]
              exact pairs.imp fun x y pair => pair.imp id (hm x y)
          · rw [ite_eq_left (bne_iff_ne.mpr len)] at h
            unwind h
            cases Result.ok_injective h
      · simp only [bne_iff_ne.mpr he, ↓reduceIte] at h
        unwind h
        cases Result.ok_injective h
    · simp only [bne_iff_ne.mpr hn, ↓reduceIte] at h
      unwind h
      cases Result.ok_injective h
  · unwind h
    cases Result.ok_injective h

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  close_equal_pair h ih wf hinv inserted viewA viewB pair_push

resume_proof equal_expr_loop_checked := by
  split at h
  · peel h as ⟨na, readNa⟩
    peel h as ⟨nb, readNb⟩
    simp only [num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq_spec, bind_ok] at h
    by_cases yes : na.val = nb.val
    · simp only [yes, decide_true, ↓reduceIte] at h
      unwind h
      obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf hinv
      exact ⟨hl, hm, walk.visit inserted (fun _ hq => hq) (.inr (.inr
        ⟨_, _, equal_nat_view wf.packed viewA readNa, equal_nat_view wf.packed viewB readNb, yes⟩))⟩
    · simp only [yes, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      unwind h
      cases Result.ok_injective h
  · unwind h
    cases Result.ok_injective h

finish_proof equal_expr_loop_checked := by
  split at h
  · peel h as ⟨sa, readSa⟩
    peel h as ⟨sb, readSb⟩
    rw [Leap.Refinement.Models.str_partialEq_spec] at h
    by_cases yes : sa = sb
    · simp only [yes, decide_true, bind_ok, ↓reduceIte] at h
      unwind h
      obtain ⟨hl, hm, walk⟩ := ih _ _ _ _ _ _ h wf hinv
      obtain ⟨ta, ca, ha⟩ := equal_str_view wf.packed viewA readSa
      obtain ⟨tb, cb, hb⟩ := equal_str_view wf.packed viewB readSb
      have textEq := equal_str_deref_injective ha (yes.symm ▸ hb)
      exact ⟨hl, hm, walk.visit inserted (fun _ hq => hq) (.inr (.inr ⟨_, _, ca, cb, textEq⟩))⟩
    · simp only [yes, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
  · unwind h
    cases Result.ok_injective h

/-- `Equal.expr` returning `true` extends `EqualInv` monotonically and certifies
`a = b ∨ SetMem eq'.exprs (a, b)`. -/
theorem equal_expr_sound {t : term.Terms} {eq eq' : declaration.identical.Equal} {a b : U32}
    (hwfS : TermStoreWF t.scope) (hinv : EqualInv t eq)
    (hcall : declaration.identical.Equal.expr eq t a b = .ok (true, eq')) :
    EqualInv t eq' ∧
    (∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y)) ∧
    (∀ x y, SetMem eq.exprs (x, y) → SetMem eq'.exprs (x, y)) ∧
    (a = b ∨ SetMem eq'.exprs (a, b)) := by
  unfold declaration.identical.Equal.expr at hcall
  by_cases same : a = b
  · rw [ite_eq_left same] at hcall
    cases Result.ok_injective hcall
    exact ⟨hinv, fun _ _ h => h, fun _ _ h => h, .inl same⟩
  · simp only [same, ↓reduceIte, lift, bind_ok] at hcall
    peel hcall as ⟨out, hloop⟩
    cases out with
    | inr _ => cases (Prod.mk.inj (Result.ok_injective hcall)).1
    | inl verified =>
      cases Result.ok_injective hcall
      obtain ⟨hl, levels, walked⟩ := equal_expr_loop_checked _ _ _ _ _ _ hloop hwfS hinv.1
      have exprs : ∀ x y, SetMem eq.exprs (x, y) → SetMem eq'.exprs (x, y) :=
        fun x y h => walked.mono (x, y) h
      refine ⟨⟨hl, ?_⟩, levels, exprs, walked.settled (a, b) (by change (a,b) ∈ [(a,b)]; simp)⟩
      intro x y h
      rcases walked.checked (x,y) h with old | valid
      · exact (hinv.2 x y old).mono levels exprs
      · exact valid

/-- Correspondence for the rows that an identical redeclaration reads. -/
structure RedeclarationRows (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  envRows : EnvRows s.env g.rows
  complete : ∀ r ∈ Model.allRows k.entries, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  sound : ∀ h raw, g.rows h = some raw → ∃ r ∈ Model.allRows k.entries, DenotesRow s raw r
  identityOK : DeclIdentityOK s k.entries g.rows

structure RedeclarationFacts (s : parse.Input) (k : Model.K) (g : RepGhost) : Prop where
  arenas : DenotationArenasOK s
  rows : RedeclarationRows s k g

theorem RedeclarationFacts.of_rep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (rep : Rep s k g ctr) : RedeclarationFacts s k g := by
  obtain ⟨_, _, phys, rows, _⟩ := rep
  exact ⟨phys.core.denotationArenas, rows.envRows, rows.complete, rows.sound, rows.identityOK⟩

/-- `Equal.signature` returning `true` certifies exact name and parameter-list equality and
transfers `DenotesSig` from the installed `old` row to the submitted `rawSig`. -/
theorem equal_signature_sound_of_arenas {s : parse.Input}
    {eq eq' : declaration.identical.Equal} {rawSig : declaration.Signature} {old : env.Decl}
    (hp : DenotationArenasOK s) (hinv : EqualInv s.t eq)
    (hcall : declaration.identical.Equal.signature eq s rawSig old = .ok (true, eq')) :
    EqualInv s.t eq' ∧
    rawSig.«name» = old.«name» ∧
    rawSig.params.val = old.params.val ∧
    ∀ sig, DenotesSig s old sig →
      DenotesName s rawSig.«name» sig.name ∧
      List.Forall₂ (DenotesName s) rawSig.params.val sig.params ∧
      DenotesTerm s rawSig.ty sig.type := by
  unfold declaration.identical.Equal.signature at hcall
  split at hcall
  · rename_i hnm
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      cases (Prod.mk.inj (Result.ok_injective hcall)).1
    | true =>
      simp only [↓reduceIte] at hcall
      obtain ⟨hinv', -, -, hpair⟩ :=
        equal_expr_sound hp.terms.store.terms.store hinv hcall
      have hpar : rawSig.params.val = old.params.val := vec_u32_eq_true hb
      refine ⟨hinv', hnm, hpar, fun sig hsig => ?_⟩
      exact ⟨hnm ▸ hsig.1, hpar ▸ hsig.2.1, hinv'.denotesTerm hsig.2.2 _ hpair⟩
  · cases (Prod.mk.inj (Result.ok_injective hcall)).1

/-- `declaration.identical.hints_equal` returning `true` implies equal model `Hints`. -/
theorem hints_equal_sound {a b : env.Hints}
    (hcall : declaration.identical.hints_equal a b = .ok true) :
    hintsOfRaw a = hintsOfRaw b := by
  unfold declaration.identical.hints_equal at hcall
  cases a <;> cases b <;> simp only [hintsOfRaw] at hcall ⊢
  all_goals first
    | (cases Result.ok_injective hcall)
    | (have heq := Result.ok_injective hcall
       simp only [decide_eq_true_eq] at heq
       rw [heq])

/-- A fresh `Fingerprints::default().expr(s, e)` call returning `.Ok f` inspects `try_view_node e`
on its first step, so `e` is in range of `s.t.scope` and denotes a `Model.Term`. -/
theorem fingerprints_expr_denotes_of_arenas {s : parse.Input}
    {fp₀ fp' : declaration.identical.Fingerprints} {e : U32} {f : U128}
    (hp : DenotationArenasOK s)
    (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok fp₀)
    (hcall : declaration.identical.Fingerprints.expr fp₀ s e = .ok (.Ok f, fp')) :
    ∃ tm, DenotesTerm s e tm := by
  have miss : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32
      U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 fp₀.exprs e = .ok false := by
    erw [Leap.Refinement.Models.hashMap_contains_key_spec _ _ _ Leap.Refinement.Models.eqSpec_u32]
    unfold declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default at hdef
    obtain ⟨tab, htab, hdef⟩ := bind_eq_ok hdef
    iterate 3 obtain ⟨_, -, hdef⟩ := bind_eq_ok hdef
    cases Result.ok_injective hdef
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at htab
    obtain ⟨_, -, htab⟩ := bind_eq_ok htab
    cases Result.ok_injective htab
    rfl
  unfold declaration.identical.Fingerprints.expr at hcall
  simp only [lift, bind_ok] at hcall
  rw [declaration.identical.Fingerprints.expr_loop.eq_def] at hcall
  peel hcall as ⟨product, hpop⟩
  obtain ⟨next, work⟩ := product
  have nextEq : next = some (e, false) := (vec_pop_last hpop).2
  rw [nextEq] at hcall
  simp only [Aeneas.Std.uncurry_apply_pair, miss, bind_ok, Bool.false_eq_true, ↓reduceIte,
    term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hcall
  peel hcall as ⟨v, hview⟩
  cases v with
  | none =>
    peel hcall as ⟨err, _ignored⟩
    cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some view =>
    exact denotesTerm_total_of_arenas hp (try_view_node_packed hview)

/-! ### 3. Per-declaration identical helpers (`identical_constructor`, `identical_type`,
`identical_block`, `identical_mutual_definitions`) -/

private theorem equal_decl_index {ev : env.Environment} {rows : U32 → Option env.Decl}
    {n : U32} {d : env.Decl} (hrows : EnvRows ev rows)
    (h : storage.Map.Insts.CoreOpsIndexIndexShared0QV.index U32.Insts.CoreHashHash
      core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord ev.decls n = .ok d) : rows n = some d := by
  unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index at h
  have found := hrows.map n
  unfold lookupDeclInMap at found
  cases hr : rows n <;> simp only [hr] at found
  · rw [found, bind_ok] at h
    simp [core.option.Option.expect, ofOption] at h
  · rw [found, bind_ok] at h
    cases Result.ok_injective h
    rfl

private theorem equal_model_row {s : parse.Input} {k : Model.K} {g : RepGhost}
    (hrows : RedeclarationRows s k g) (keys : NameKeysOK s.env) {n : U32} {d : env.Decl}
    (hd : g.rows n = some d) : ∃ r, Model.findRow k.entries r.name = some r ∧ DenotesRow s d r := by
  obtain ⟨r, mem, den⟩ := hrows.sound n d hd
  cases hit : Model.findRow k.entries r.name with
  | none =>
    unfold Model.findRow at hit
    have no := List.find?_eq_none.mp hit r mem
    simp at no
  | some found =>
    have foundHit := hit
    unfold Model.findRow at foundHit
    have equalNames : (found.name == r.name) = true := List.find?_some (p := fun row : Model.Row => row.name == r.name) foundHit
    have eqName := beq_iff_eq.mp equalNames
    have inRows := List.mem_of_find?_eq_some foundHit
    obtain ⟨m, row, hm, hden⟩ := hrows.complete found inRows
    have readName : DenotesName s row.name r.name := by simpa only [eqName] using hden.name
    have same := DenotesName.inj keys readName den.name
    have slot := (hrows.envRows.names m row hm).symm.trans (same.trans (hrows.envRows.names n d hd))
    subst m
    rw [hd] at hm
    cases hm
    exact ⟨found, by rw [eqName]; exact hit, hden⟩

private theorem row_signature {s : parse.Input} {d : env.Decl} {r : Model.Row}
    (h : DenotesRow s d r) : DenotesSig s d ⟨r.name, r.params, r.type⟩ := ⟨h.name, h.params, h.type⟩

private theorem equal_guard {T : Type} [BEq T] [LawfulBEq T] {a b : T}
    (h : ¬ (a != b) = true) : a = b := by
  by_contra hn
  exact h (bne_iff_ne.mpr hn)

private theorem equal_ctor_fields {old : env.Decl} {parent blockParams : U32}
    {c : declaration.Constructor} {ind : U32} {np nf : Usize} {sf : Bool}
    (kind : old.kind = .Constructor ind np nf) (unsafeEq : old.unsafe_ = sf)
    (hind : ¬ (ind != parent) = true) (hnp : ¬ (np != UScalar.cast .Usize blockParams) = true)
    (hnf : ¬ (nf != UScalar.cast .Usize c.fields) = true) (hsf : ¬ (sf != c.unsafe_) = true) :
    old.kind = .Constructor parent (UScalar.cast .Usize blockParams) (UScalar.cast .Usize c.fields) ∧
      old.unsafe_ = c.unsafe_ := by
  rw [kind, equal_guard hind, equal_guard hnp, equal_guard hnf, unsafeEq, equal_guard hsf]
  exact ⟨rfl, rfl⟩

/-- `identical_constructor` succeeding preserves `EqualInv` and produces the matching installed
constructor row `rc` in `k.entries`. -/
theorem identical_constructor_sound_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {eq eq' : declaration.identical.Equal} {c : declaration.Constructor}
    {parent blockParams : U32}
    (hrep : RedeclarationFacts s k g) (hinv : EqualInv s.t eq)
    (hcall : declaration.identical.Input.identical_constructor s eq c parent blockParams =
      .ok (.Ok (), eq')) :
    EqualInv s.t eq' ∧
    ∃ (sig : Model.Signature) (rc : Model.Row) (pNm : Model.Name),
      DenotesName s c.signature.«name» sig.name ∧
      List.Forall₂ (DenotesName s) c.signature.params.val sig.params ∧
      DenotesTerm s c.signature.ty sig.type ∧
      DenotesName s parent pNm ∧
      Model.findRow k.entries sig.name = some rc ∧
      Model.SigEq sig rc ∧
      rc.partialFlag = false ∧
      rc.unsafeFlag = c.unsafe_ ∧
      rc.kind = .ctor pNm blockParams.val c.fields.val := by
  obtain ⟨hp, hrows⟩ := hrep
  unfold declaration.identical.Input.identical_constructor at hcall
  simp only [env.Environment.impl.decls, lift, bind_ok, alloc.sync.Arc.deref] at hcall
  obtain ⟨old, hindex, hcall⟩ := bind_eq_ok hcall
  have hold := equal_decl_index hrows.envRows hindex
  obtain ⟨⟨b, q⟩, signature, hcall⟩ := bind_eq_ok hcall
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    unwind hcall
    cases Result.ok_injective hcall
  | true =>
    simp only [↓reduceIte] at hcall
    by_cases partialFlag : old.partial = true
    · rw [ite_eq_left partialFlag] at hcall
      unwind hcall
      cases Result.ok_injective hcall
    · rw [ite_eq_right partialFlag] at hcall
      have partialOff : old.partial = false := Bool.eq_false_of_not_eq_true partialFlag
      have fields : old.kind = .Constructor parent (UScalar.cast .Usize blockParams) (UScalar.cast .Usize c.fields) ∧
          old.unsafe_ = c.unsafe_ ∧ q = eq' := by
        have identOK := hrows.identityOK _ old hold
        simp only [core.option.Option.as_deref, alloc.sync.Arc.deref, bind_ok] at hcall
        cases hIdentity : old.identity <;> simp only [hIdentity, bind_ok] at hcall identOK
        all_goals unwind hcall
        all_goals cases Result.ok_injective hcall
        all_goals
          have verified : old.kind = .Constructor parent (UScalar.cast .Usize blockParams)
              (UScalar.cast .Usize c.fields) ∧ old.unsafe_ = c.unsafe_ := by
            first
            | obtain ⟨ctor, safety⟩ := identOK
              exact equal_ctor_fields (c := c) ctor safety (by assumption) (by assumption)
                (by assumption) (by assumption)
            | exact equal_ctor_fields (old := old) (c := c) (by assumption) rfl (by assumption)
                (by assumption) (by assumption) (by assumption)
          exact ⟨verified.1, verified.2, rfl⟩
      obtain ⟨kind, unsafeEq, rfl⟩ := fields
      obtain ⟨r, find, den⟩ := equal_model_row hrows hp.keys hold
      obtain ⟨valid, _, _, transfer⟩ := equal_signature_sound_of_arenas hp hinv signature
      have submit := transfer _ (row_signature den)
      have knd := den.kind
      rw [kind] at knd
      cases hk : r.kind <;> simp only [hk, DenotesKind] at knd
      case ctor pNm np' nf' =>
        obtain ⟨hpNm, npVal, nfVal⟩ := knd
        refine ⟨valid, ⟨r.name, r.params, r.type⟩, r, pNm, submit.1, submit.2.1, submit.2.2,
          hpNm, find, ⟨rfl, rfl, rfl⟩, den.partialEq.symm.trans partialOff, den.unsafeEq.symm.trans unsafeEq, ?_⟩
        rw [hk, ← npVal, U32.cast_Usize_val_eq, ← nfVal, U32.cast_Usize_val_eq]

private def CtorMatches (s : parse.Input) (raw : declaration.Constructor) (c : Model.CtorDecl) : Prop :=
  DenotesName s raw.signature.«name» c.sig.name ∧
  List.Forall₂ (DenotesName s) raw.signature.params.val c.sig.params ∧
  DenotesTerm s raw.signature.ty c.sig.type ∧ raw.fields.val = c.fields ∧ raw.unsafe_ = c.unsafeFlag

private def CtorInstalled (k : Model.K) (p : Model.Name) (n : Nat) (c : Model.CtorDecl) : Prop :=
  ∃ r, Model.findRow k.entries c.sig.name = some r ∧ Model.SigEq c.sig r ∧
    r.partialFlag = false ∧ r.unsafeFlag = c.unsafeFlag ∧ r.kind = .ctor p n c.fields

private theorem equal_type_loop (k : Model.K) (g : RepGhost) (parent : Model.Name) :
    ∀ s eq i (blockParams : U32) old m np ni (tags names : alloc.vec.Vec U32) u
      (index : Usize) n params ty kind uns part id depth rec nonempty out eq',
      declaration.identical.Input.identical_type_loop s eq i blockParams old m np ni tags names u index
        n params ty kind uns part id depth rec nonempty = .ok out →
      (out = .inr eq' ∨ out = .inl (.Ok (), eq')) →
      RedeclarationFacts s k g → EqualInv s.t eq → DenotesName s i.signature.«name» parent →
      tags.val.length = i.constructors.val.length →
      EqualInv s.t eq' ∧ ∃ ctors : List Model.CtorDecl,
        List.Forall₂ (CtorMatches s) (i.constructors.val.drop index.val) ctors ∧
        List.Forall₂ (DenotesName s) (tags.val.drop index.val) (ctors.map (·.sig.name)) ∧
        ∀ c ∈ ctors, CtorInstalled k parent blockParams.val c := by
  partial_induct declaration.identical.Input.identical_type_loop
  intro loop ih s eq i blockParams old m np ni tags names u index n params ty kind uns part id depth rec nonempty out eq' h accepted hrep hinv hparent hlen
  by_cases more : index < i.constructors.len
  · simp only [more, ↓reduceIte] at h
    peel h as ⟨ctor, readCtor⟩
    peel h as ⟨tag, readTag⟩
    by_cases hn : tag = ctor.signature.«name»
    · simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      peel h as ⟨step, call⟩
      obtain ⟨verdict, next⟩ := step
      cases verdict with
      | Err e =>
        unwind h
        cases Result.ok_injective h
        rcases accepted with bad | bad <;> cases bad
      | Ok result =>
        cases result
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at h
        obtain ⟨valid, sig, row, p, dn, dp, dt, parentRead, found, sigEq, npart, safe, knd⟩ :=
          identical_constructor_sound_of_facts hrep hinv call
        have sameParent := DenotesName.functional parentRead hparent
        subst p
        let c : Model.CtorDecl := ⟨sig, ctor.fields.val, ctor.unsafe_⟩
        have ci : CtorMatches s ctor c := ⟨dn, dp, dt, rfl, rfl⟩
        have installed : CtorInstalled k parent blockParams.val c := ⟨row, found, sigEq, npart, safe, knd⟩
        obtain ⟨final, ctors, matched, readNames, ir⟩ := ih s next i blockParams old m np ni tags names u _ n params ty kind uns part id depth rec nonempty out eq' h accepted
          hrep valid hparent hlen
        have ai : index.val < i.constructors.val.length := more
        have bi : index.val < tags.val.length := by omega
        obtain ⟨_, readA⟩ := Leap.Refinement.Models.vec_index_val readCtor
        obtain ⟨_, readB⟩ := Leap.Refinement.Models.vec_index_val readTag
        have headA : i.constructors.val[index.val] = ctor := readA.symm
        have headB : tags.val[index.val] = tag := readB.symm
        have succ := Leap.Refinement.Models.usize_wrapping_succ_val index ai i.constructors.property
        rw [succ] at matched readNames
        rw [← List.cons_getElem_drop_succ (h := ai), ← List.cons_getElem_drop_succ (h := bi), headA, headB]
        refine ⟨final, c :: ctors, .cons ci matched, .cons (hn.symm ▸ dn) readNames, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact installed
        · exact ir _ hx
    · rw [ite_eq_left (bne_iff_ne.mpr hn)] at h
      unwind h
      cases Result.ok_injective h
      rcases accepted with bad | bad <;> cases bad
  · simp only [more, ↓reduceIte] at h
    cases Result.ok_injective h
    rcases accepted with eqOut | bad
    · cases Sum.inr.inj eqOut
      have hn : i.constructors.val.length ≤ index.val := Nat.le_of_not_gt more
      refine ⟨hinv, [], ?_, ?_, by simp⟩
      · rw [List.drop_eq_nil_of_le hn]; exact .nil
      · rw [List.drop_eq_nil_of_le (by omega)]; exact .nil
    · cases bad

private theorem equal_vec_ne_false {a b : alloc.vec.Vec U32}
    (h : core.cmp.impls.PartialEqShared.ne (core.cmp.PartialEqVec core.cmp.PartialEqU32) a b = .ok false) :
    a.val = b.val := by
  exact vec_u32_ne_false h

private theorem names_forall₂_functional {s : parse.Input} {raw : List U32} {names names' : List Model.Name}
    (h : List.Forall₂ (DenotesName s) raw names) (h' : List.Forall₂ (DenotesName s) raw names') : names = names' := by
  induction h generalizing names' with
  | nil => cases h'; rfl
  | cons h ht ih =>
    cases h' with
    | cons h' ht' => rw [DenotesName.functional h h', ih ht']

/-- `identical_type` succeeding preserves `EqualInv` and produces the matching installed former
row and constructor rows in `k.entries`. -/
theorem identical_type_sound_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {eq eq' : declaration.identical.Equal} {i : declaration.Inductive}
    {blockParams : U32} {names : alloc.vec.Vec U32} {mNames : List Model.Name}
    (hrep : RedeclarationFacts s k g) (hinv : EqualInv s.t eq)
    (hnames : List.Forall₂ (DenotesName s) names.val mNames)
    (hcall : declaration.identical.Input.identical_type s eq i blockParams names =
      .ok (.Ok (), eq')) :
    EqualInv s.t eq' ∧
    ∃ (sig : Model.Signature) (ctors : List Model.CtorDecl) (r : Model.Row),
      DenotesName s i.signature.«name» sig.name ∧
      List.Forall₂ (DenotesName s) i.signature.params.val sig.params ∧
      DenotesTerm s i.signature.ty sig.type ∧
      List.Forall₂ (fun (rc : declaration.Constructor) (mc : Model.CtorDecl) =>
        DenotesName s rc.signature.«name» mc.sig.name ∧
        List.Forall₂ (DenotesName s) rc.signature.params.val mc.sig.params ∧
        DenotesTerm s rc.signature.ty mc.sig.type ∧
        rc.fields.val = mc.fields ∧ rc.unsafe_ = mc.unsafeFlag)
        i.constructors.val ctors ∧
      Model.findRow k.entries sig.name = some r ∧
      Model.SigEq sig r ∧ r.partialFlag = false ∧ r.unsafeFlag = i.unsafe_ ∧
      (∃ rec refl nst res idx,
        r.kind = .former blockParams.val i.indices.val (ctors.map (·.sig.name))
          rec refl nst mNames res idx) ∧
      ∀ c ∈ ctors, ∃ rc, Model.findRow k.entries c.sig.name = some rc ∧
        Model.SigEq c.sig rc ∧ rc.partialFlag = false ∧ rc.unsafeFlag = c.unsafeFlag ∧
        rc.kind = .ctor sig.name blockParams.val c.fields := by
  have rep := hrep
  obtain ⟨hp, hrows⟩ := hrep
  unfold declaration.identical.Input.identical_type at hcall
  simp only [env.Environment.impl.decls, lift, bind_ok, alloc.sync.Arc.deref] at hcall
  obtain ⟨old, hindex, hcall⟩ := bind_eq_ok hcall
  have hold := equal_decl_index hrows.envRows hindex
  obtain ⟨⟨b, q⟩, signature, hcall⟩ := bind_eq_ok hcall
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    unwind hcall
    cases Result.ok_injective hcall
  | true =>
    simp only [↓reduceIte] at hcall
    by_cases partialFlag : old.partial = true
    · rw [ite_eq_left partialFlag] at hcall
      unwind hcall
      cases Result.ok_injective hcall
    · rw [ite_eq_right partialFlag] at hcall
      have partialOff : old.partial = false := Bool.eq_false_of_not_eq_true partialFlag
      have ident := hrows.identityOK _ old hold
      simp only [core.option.Option.as_deref, alloc.sync.Arc.deref, bind_ok] at hcall
      cases hid : old.identity with
      | none =>
        simp only [hid, bind_ok] at hcall
        unwind hcall
        cases Result.ok_injective hcall
      | some shape =>
        cases shape <;> simp only [hid, bind_ok] at hcall ident
        case Inductive =>
          rename_i np ni tags all n x y uns
          obtain ⟨rec, refl, nst, res, idx, kind, unsafeEq⟩ := ident
          have accepted : ∃ checked,
              declaration.identical.Input.identical_type_loop s q i blockParams old s.env.decls np ni
                tags all uns 0#usize old.name old.params old.ty old.kind old.unsafe_ old.partial old.identity
                n x y = .ok checked ∧ (checked = .inr eq' ∨ checked = .inl (.Ok (), eq')) ∧
              np = UScalar.cast .Usize blockParams ∧ ni = UScalar.cast .Usize i.indices ∧
              all.val = names.val ∧ uns = i.unsafe_ ∧ tags.val.length = i.constructors.val.length := by
            unwind hcall
            all_goals try (cases Result.ok_injective hcall; done)
            all_goals
              cases Result.ok_injective hcall
              refine ⟨_, by rwa [hid], ?_, equal_guard (by assumption), equal_guard (by assumption),
                ?_, equal_guard (by assumption), ?_⟩
              · first | exact .inl rfl | exact .inr rfl
              · apply equal_vec_ne_false
                simp only [Bool.not_eq_true] at *
                subst_vars
                assumption
              · exact congrArg UScalar.val (equal_guard (by assumption) : tags.len = i.constructors.len)
          obtain ⟨checked, run, done_, npEq, niEq, allEq, unsEq, ctorsLen⟩ := accepted
          obtain ⟨row, found, den⟩ := equal_model_row hrows hp.keys hold
          obtain ⟨valid, _, _, transfer⟩ := equal_signature_sound_of_arenas hp hinv signature
          have submit := transfer _ (row_signature den)
          let sig : Model.Signature := ⟨row.name, row.params, row.type⟩
          obtain ⟨eqFinal, ctors, ctorDen, ctorNames, ctorRows⟩ := equal_type_loop k g sig.name
            s q i blockParams old s.env.decls np ni tags all uns 0#usize old.name old.params old.ty
            old.kind old.unsafe_ old.partial old.identity n x y checked eq' run done_ rep valid submit.1 ctorsLen
          have hkind := den.kind
          rw [kind] at hkind
          cases hmk : row.kind <;> simp only [hmk, DenotesKind] at hkind
          case former p j mc recM reflM nstM namesM resM idxM =>
            obtain ⟨pn, jj, hc, _, _, _, hall, _, _⟩ := hkind
            simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at ctorDen ctorNames
            have formerNames := names_forall₂_functional (allEq ▸ hall) hnames
            have ctorsEq := names_forall₂_functional hc ctorNames
            refine ⟨eqFinal, sig, ctors, row, submit.1, submit.2.1, submit.2.2, ctorDen, found,
              ⟨rfl, rfl, rfl⟩, den.partialEq.symm.trans partialOff, den.unsafeEq.symm.trans (unsafeEq.trans unsEq),
              ⟨recM, reflM, nstM, resM, idxM, ?_⟩, ctorRows⟩
            rw [hmk, ← pn, npEq, U32.cast_Usize_val_eq, ← jj, niEq, U32.cast_Usize_val_eq, ctorsEq, formerNames]


        all_goals unwind hcall
        all_goals cases Result.ok_injective hcall

private abbrev NameSet := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private def ctorName (c : declaration.Constructor) : U32 := c.signature.«name»
private def formerName (i : declaration.Inductive) : U32 := i.signature.«name»
private def blockNames (is : List declaration.Inductive) : List U32 :=
  is.flatMap (fun i => formerName i :: i.constructors.val.map ctorName)

private theorem equal_vec_iter {T : Type} {v : alloc.vec.Vec T} {it : core.slice.iter.Iter T}
    (h : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global v = .ok it) :
    sliceRest it = v.val := by
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at h
  unfold core.slice.Slice.iter at h
  cases Result.ok_injective h
  rfl

private theorem equal_next_nil {T : Type} {it it' : core.slice.iter.Iter T}
    (h : core.slice.iter.IteratorSliceIter.next it = .ok (none, it')) : sliceRest it = [] :=
  List.head?_eq_none_iff.mp (slice_next_rest h).1.symm

private theorem equal_next_cons {T : Type} {it it' : core.slice.iter.Iter T} {x : T}
    (h : core.slice.iter.IteratorSliceIter.next it = .ok (some x, it')) : sliceRest it = x :: sliceRest it' := by
  obtain ⟨head, tail⟩ := slice_next_rest h
  cases hs : sliceRest it with
  | nil => simp [hs] at head
  | cons y ys => simp only [hs, List.head?_cons, Option.some.injEq, List.tail_cons] at head tail; rw [head, tail]

private theorem equal_ctor_scan (s : parse.Input) (block : declaration.InductiveBlock) :
    ∀ iter (used : NameSet) occupied missing s' block' (after : NameSet) occupied' missing',
      declaration.identical.Input.identical_block_loop0_loop1 iter s block used occupied missing =
        .ok (.inl (s', block', after, occupied', missing')) →
      s' = s ∧ block' = block ∧
      let names := (sliceRest iter).map ctorName
      names.Nodup ∧ (∀ nm ∈ names, ¬ SetMem used nm) ∧
      ∀ nm, SetMem after nm ↔ SetMem used nm ∨ nm ∈ names := by
  partial_induct declaration.identical.Input.identical_block_loop0_loop1
  intro loop ih iter used occupied missing s' block' after occupied' missing' h
  peel h as ⟨next, read⟩
  obtain ⟨item, it⟩ := next
  cases item with
  | none =>
    cases Result.ok_injective h
    simp only [equal_next_nil read, List.map_nil, List.nodup_nil, List.not_mem_nil, or_false,
      forall_const, false_implies, and_self, iff_self]
  | some c =>
    have rest := equal_next_cons read
    peel h as ⟨step, insert⟩
    obtain ⟨fresh, used'⟩ := step
    obtain ⟨new, _, inserted⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 insert
    cases fresh with
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      unwind h
      cases Result.ok_injective h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      unwind h
      all_goals
        obtain ⟨rfl, rfl, noDup, disjoint, union⟩ := ih _ _ _ _ _ _ _ _ _ h
        simp only [rest, List.map_cons]
        refine ⟨True.intro, True.intro, List.nodup_cons.mpr ⟨?_, noDup⟩, ?_, ?_⟩
        · intro duplicate
          exact disjoint _ duplicate ((inserted _).mpr (.inl rfl))
        · intro nm mem prior
          rcases List.mem_cons.mp mem with rfl | mem
          · exact new rfl prior
          · exact disjoint _ mem ((inserted _).mpr (.inr prior))
        · intro nm
          rw [union, inserted, List.mem_cons]
          tauto

private inductive TypesChecked (s : parse.Input) (block : declaration.InductiveBlock)
    (names : alloc.vec.Vec U32) : declaration.identical.Equal → List declaration.Inductive → Prop
  | nil (eq : declaration.identical.Equal) : TypesChecked s block names eq (List.nil : List declaration.Inductive)
  | cons {eq eq' i rest} :
      declaration.identical.Input.identical_type s eq i block.params names = .ok (.Ok (), eq') →
      TypesChecked s block names eq' rest → TypesChecked s block names eq (i :: rest)

private theorem equal_types_pass (s : parse.Input) (block : declaration.InductiveBlock)
    (names : alloc.vec.Vec U32) :
    ∀ iter eq out, declaration.identical.Input.identical_block_loop0_loop0 iter s block names eq = .ok out →
      (out = .inl () ∨ out = .inr (.Ok true)) → TypesChecked s block names eq (sliceRest iter) := by
  partial_induct declaration.identical.Input.identical_block_loop0_loop0
  intro loop ih iter eq out h accepted
  peel h as ⟨next, read⟩
  obtain ⟨item, it⟩ := next
  cases item with
  | none => rw [equal_next_nil read]; exact .nil eq
  | some i =>
    peel h as ⟨step, call⟩
    obtain ⟨r, eq'⟩ := step
    cases r with
    | Err e =>
      cases Result.ok_injective h
      rcases accepted with bad | bad <;> cases bad
    | Ok trivialResult =>
      cases trivialResult
      rw [equal_next_cons read]
      exact .cons call (ih _ _ _ h accepted)

private theorem equal_block_scan :
    ∀ iter s block names (used : NameSet) occupied missing,
      declaration.identical.Input.identical_block_loop0 iter s block names used occupied missing = .ok (.Ok true) →
      (blockNames (sliceRest iter)).Nodup ∧
      (∀ nm ∈ blockNames (sliceRest iter), ¬ SetMem used nm) ∧
      ∃ (all : alloc.vec.Vec U32) (eq : declaration.identical.Equal),
        all.val = names.val ++ (sliceRest iter).map formerName ∧
        EqualInv s.t eq ∧ TypesChecked s block all eq block.types.val := by
  partial_induct declaration.identical.Input.identical_block_loop0
  intro loop ih iter s block names used occupied missing h
  peel h as ⟨next, read⟩
  obtain ⟨item, it⟩ := next
  cases item with
  | none =>
    have nil := equal_next_nil read
    cases occupied <;> cases missing <;> simp only [↓reduceIte, Bool.false_eq_true] at h
    all_goals try (unwind h; cases Result.ok_injective h; done)
    peel h as ⟨eq, fresh⟩
    peel h as ⟨pass, start⟩
    peel h as ⟨out, solve⟩
    have accepted : out = .inl () ∨ out = .inr (.Ok true) := by
      cases out with
      | inl u => exact .inl (by cases u; rfl)
      | inr r => cases Result.ok_injective h; exact .inr rfl
    have checked := equal_types_pass s block names _ _ _ solve accepted
    rw [equal_vec_iter start] at checked
    simp only [nil, blockNames, List.flatMap_nil, List.nodup_nil, List.not_mem_nil, List.map_nil,
      List.append_nil, false_implies, implies_true, true_and]
    exact ⟨names, eq, rfl, equal_default_inv fresh, checked⟩
  | some i =>
    have rest := equal_next_cons read
    peel h as ⟨names', pushed⟩
    peel h as ⟨step, insert⟩
    obtain ⟨fresh, used'⟩ := step
    obtain ⟨new, _, inserted⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 insert
    cases fresh with
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      unwind h
      cases Result.ok_injective h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      peel h as ⟨mapping, _ignored⟩
      peel h as ⟨hasRow, _ignored⟩
      obtain ⟨⟨occ, miss⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨ci, started⟩
      peel h as ⟨scan, scanned⟩
      cases scan with
      | inr e => cases Result.ok_injective h
      | inl state =>
        obtain ⟨s', b', after, occ', miss'⟩ := state
        obtain ⟨sameS, sameB, ctorsUnique, ctorNew, visited⟩ :=
          equal_ctor_scan s block ci used' occ miss s' b' after occ' miss' scanned
        subst s'
        subst b'
        rw [equal_vec_iter started] at ctorsUnique ctorNew visited
        obtain ⟨tailUnique, tailNew, all, eq, allNames, valid, checked⟩ := ih it s block names' after occ' miss' h
        have start := Leap.Refinement.Models.vec_push_val pushed
        rw [rest]
        simp only [blockNames, List.flatMap_cons, List.cons_append, List.map_cons]
        refine ⟨List.nodup_cons.mpr ⟨?_, ?_⟩, ?_, all, eq, ?_, valid, checked⟩
        · intro mem
          rcases List.mem_append.mp mem with mem | mem
          · exact ctorNew _ mem ((inserted _).mpr (.inl rfl))
          · exact tailNew _ mem ((visited _).mpr (.inl ((inserted _).mpr (.inl rfl))))
        · refine List.pairwise_append.mpr ⟨ctorsUnique, tailUnique, fun a ha b hb eq => ?_⟩
          subst b
          exact tailNew _ hb ((visited _).mpr (.inr ha))
        · intro nm mem prior
          rcases List.mem_cons.mp mem with rfl | mem
          · exact new rfl prior
          · rcases List.mem_append.mp mem with mem | mem
            · exact ctorNew _ mem ((inserted _).mpr (.inr prior))
            · exact tailNew _ mem ((visited _).mpr (.inl ((inserted _).mpr (.inr prior))))
        · simpa only [start, List.append_assoc, List.singleton_append, formerName] using allNames

private theorem TypesChecked.names_denote {s : parse.Input} {block : declaration.InductiveBlock}
    {names : alloc.vec.Vec U32} {eq : declaration.identical.Equal} {is : List declaration.Inductive}
    {k : Model.K} {g : RepGhost} (hrep : RedeclarationFacts s k g)
    (checked : TypesChecked s block names eq is) :
    ∃ ms, List.Forall₂ (DenotesName s) (is.map formerName) ms := by
  induction checked with
  | nil => exact ⟨[], .nil⟩
  | @cons eq eq' i rest call tail ih =>
    obtain ⟨hp, hrows⟩ := hrep
    unfold declaration.identical.Input.identical_type at call
    simp only [env.Environment.impl.decls, lift, bind_ok, alloc.sync.Arc.deref] at call
    obtain ⟨old, hindex, _⟩ := bind_eq_ok call
    have read := equal_decl_index hrows.envRows hindex
    obtain ⟨row, _, den⟩ := equal_model_row hrows hp.keys read
    obtain ⟨ms, hms⟩ := ih
    have dn : DenotesName s (formerName i) row.name := by
      simpa only [formerName, hrows.envRows.names _ _ read] using den.name
    exact ⟨row.name :: ms, .cons dn hms⟩

private def TypeMatches (s : parse.Input) (raw : declaration.Inductive) (i : Model.IndDecl) : Prop :=
  DenotesName s raw.signature.«name» i.sig.name ∧
  List.Forall₂ (DenotesName s) raw.signature.params.val i.sig.params ∧
  DenotesTerm s raw.signature.ty i.sig.type ∧ raw.indices.val = i.indices ∧
  List.Forall₂ (CtorMatches s) raw.constructors.val i.ctors ∧ raw.unsafe_ = i.unsafeFlag

private def TypeInstalled (k : Model.K) (p : Nat) (members : List Model.Name) (i : Model.IndDecl) : Prop :=
  ∃ r, Model.findRow k.entries i.sig.name = some r ∧ Model.SigEq i.sig r ∧
    r.partialFlag = false ∧ r.unsafeFlag = i.unsafeFlag ∧
    (∃ rec refl nst res idx,
      r.kind = .former p i.indices (i.ctors.map (·.sig.name)) rec refl nst members res idx) ∧
    ∀ c ∈ i.ctors, CtorInstalled k i.sig.name p c

private theorem TypesChecked.denotes {s : parse.Input} {block : declaration.InductiveBlock}
    {names : alloc.vec.Vec U32} {eq : declaration.identical.Equal} {is : List declaration.Inductive}
    {k : Model.K} {g : RepGhost} (hrep : RedeclarationFacts s k g) {ms : List Model.Name}
    (checked : TypesChecked s block names eq is) (hnames : List.Forall₂ (DenotesName s) names.val ms) :
    EqualInv s.t eq → ∃ types, List.Forall₂ (TypeMatches s) is types ∧
      ∀ i ∈ types, TypeInstalled k block.params.val ms i := by
  induction checked with
  | nil => intro _; exact ⟨[], .nil, by simp⟩
  | @cons eq eq' raw rest call tail ih =>
    intro hi
    obtain ⟨next, sig, ctors, row, ds, dp, dt, dc, found, sigEq, safe, dflag, hk, ctorRows⟩ :=
      identical_type_sound_of_facts hrep hi hnames call
    obtain ⟨types, den, installed⟩ := ih next
    let i : Model.IndDecl := ⟨sig, raw.indices.val, ctors, raw.unsafe_⟩
    have matchesType : TypeMatches s raw i := ⟨ds, dp, dt, rfl, dc, rfl⟩
    have installedType : TypeInstalled k block.params.val ms i :=
      ⟨row, found, sigEq, safe, dflag, hk, ctorRows⟩
    refine ⟨i :: types, .cons matchesType den, ?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact installedType
    · exact installed _ h

private theorem type_names_match {s : parse.Input} {raw : List declaration.Inductive} {model : List Model.IndDecl}
    (h : List.Forall₂ (TypeMatches s) raw model) :
    List.Forall₂ (DenotesName s) (raw.map formerName) (model.map (·.sig.name)) := by
  induction h with
  | nil => exact .nil
  | cons h ht ih => exact .cons h.1 ih

private theorem block_names_match {s : parse.Input} {raw : List declaration.Inductive} {model : List Model.IndDecl}
    (h : List.Forall₂ (TypeMatches s) raw model) :
    List.Forall₂ (DenotesName s) (blockNames raw)
      (model.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
  induction h with
  | nil => exact .nil
  | cons h ht ih =>
    have ctors {r : List declaration.Constructor} {m : List Model.CtorDecl}
        (h : List.Forall₂ (CtorMatches s) r m) :
        List.Forall₂ (DenotesName s) (r.map ctorName) (m.map (·.sig.name)) := by
      induction h with
      | nil => exact .nil
      | cons h ht ih => exact .cons h.1 ih
    have cat {xs ys : List U32} {ns ms : List Model.Name}
        (h₁ : List.Forall₂ (DenotesName s) xs ns) (h₂ : List.Forall₂ (DenotesName s) ys ms) :
        List.Forall₂ (DenotesName s) (xs ++ ys) (ns ++ ms) := by
      induction h₁ with
      | nil => exact h₂
      | cons h ht step => exact .cons h step
    exact .cons h.1 (cat (ctors h.2.2.2.2.1) ih)

/-- `identical_block` returning `.Ok true` certifies that `block` denotes a `Model.BlockDecl`
satisfying `Model.Identical k.entries (.inductive block.params.val types)`. -/
theorem identical_block_sound_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {block : declaration.InductiveBlock}
    (hrep : RedeclarationFacts s k g)
    (hcall : declaration.identical.Input.identical_block s block = .ok (.Ok true)) :
    ∃ types : List Model.IndDecl,
      List.Forall₂ (fun (ri : declaration.Inductive) (mi : Model.IndDecl) =>
        DenotesName s ri.signature.«name» mi.sig.name ∧
        List.Forall₂ (DenotesName s) ri.signature.params.val mi.sig.params ∧
        DenotesTerm s ri.signature.ty mi.sig.type ∧
        ri.indices.val = mi.indices ∧
        List.Forall₂ (fun (rc : declaration.Constructor) (mc : Model.CtorDecl) =>
          DenotesName s rc.signature.«name» mc.sig.name ∧
          List.Forall₂ (DenotesName s) rc.signature.params.val mc.sig.params ∧
          DenotesTerm s rc.signature.ty mc.sig.type ∧
          rc.fields.val = mc.fields ∧ rc.unsafe_ = mc.unsafeFlag)
          ri.constructors.val mi.ctors ∧
        ri.unsafe_ = mi.unsafeFlag)
        block.types.val types ∧
      Model.Identical k.entries (.inductive block.params.val types) := by
  unfold declaration.identical.Input.identical_block at hcall
  peel hcall as ⟨used, _ignored⟩
  peel hcall as ⟨iter, start⟩
  have rest := equal_vec_iter start
  have nonempty : block.types.val ≠ [] := by
    intro empty
    rw [declaration.identical.Input.identical_block_loop0.eq_def] at hcall
    peel hcall as ⟨step, read⟩
    obtain ⟨item, it⟩ := step
    have none : item = none := by rw [(slice_next_rest read).1, rest, empty]; rfl
    rw [none] at hcall
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    cases Result.ok_injective hcall
  obtain ⟨unique, _, names, eq, named, valid, checked⟩ := equal_block_scan _ _ _ _ _ _ _ hcall
  rw [rest] at unique named
  simp only [alloc.vec.Vec.new] at named
  obtain ⟨ms, denNames⟩ := checked.names_denote hrep
  have namesOK : List.Forall₂ (DenotesName s) names.val ms := named.symm ▸ denNames
  obtain ⟨types, den, installed⟩ := checked.denotes hrep namesOK valid
  have memberNames := names_forall₂_functional denNames (type_names_match den)
  have allNames := block_names_match den
  obtain ⟨hp, _⟩ := hrep
  have nodup := DenotesName.nodup hp.keys allNames unique
  have someType : types ≠ [] := by
    intro nil
    have len := den.length_eq
    rw [nil, List.length_nil] at len
    exact nonempty (List.length_eq_zero_iff.mp len)
  have nonemptyNames : (types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) ≠ [] := by
    cases types with
    | nil => exact (someType rfl).elim
    | cons hd tl => simp
  refine ⟨types, den, nonemptyNames, nodup, ?_⟩
  intro t ht
  rw [← memberNames]
  exact installed t ht

private theorem equal_slice_iter {T : Type} {v : Slice T} {it : core.slice.iter.Iter T}
    (h : core.slice.Slice.iter v = .ok it) : sliceRest it = v.val := by
  unfold core.slice.Slice.iter at h
  cases Result.ok_injective h
  rfl

private theorem equal_slice_into_iter {T : Type} {v : Slice T} {it : core.slice.iter.Iter T}
    (h : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter v = .ok it) : sliceRest it = v.val :=
  equal_slice_iter h

private noncomputable abbrev MutualPredicate :=
  declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool

private def mutualPresent (rows : U32 → Option env.Decl) (d : declaration.MutualDefinition) : Bool :=
  (rows d.signature.«name»).isSome

private noncomputable def mutualPresentPhysical (inp : parse.Input) (d : declaration.MutualDefinition) : Bool :=
  open Classical in decide (∃ row, lookupDeclInMap inp.env.decls d.signature.«name» = .ok (some row))

private theorem mutual_keep : ∀ (input : parse.Input) d b input',
    MutualPredicate.call_mut input d = .ok (b, input') →
    b = mutualPresentPhysical input d ∧ input' = input := by
  intro inp d b out h
  change declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut
    inp d = .ok (b, out) at h
  unfold declaration.identical.Input.identical_mutual_definitions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MutualDefinitionBool.call_mut at h
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨hit, check, h⟩ := bind_eq_ok h
  unfold storage.Map.contains_key at check
  obtain ⟨entry, read, check⟩ := bind_eq_ok check
  change lookupDeclInMap inp.env.decls d.signature.«name» = .ok entry at read
  cases Result.ok_injective h
  cases Result.ok_injective check
  unfold mutualPresentPhysical
  rw [read]
  cases entry <;> simp [core.option.Option.is_some]

private theorem count_mutual_present {rows : U32 → Option env.Decl} {s : parse.Input}
    {it : core.slice.iter.Iter declaration.MutualDefinition} {out : Usize} (hrows : EnvRows s.env rows)
    (h : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter declaration.MutualDefinition) MutualPredicate
      { source := it, predicate := s } = .ok out) :
    out.val = ((sliceRest it).filter (mutualPresent rows)).length := by
  have pops := filter_pops (it := core.iter.traits.iterator.IteratorSliceIter declaration.MutualDefinition)
    (rest := sliceRest) (p := MutualPredicate) (q := mutualPresentPhysical) slice_pops mutual_keep
  have exactCount := countLoop_remaining pops _ 0#usize _ h (by
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
    refine (List.length_filter_le _ _).trans ?_
    unfold sliceRest
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans it.slice.property)
  have predEq : mutualPresentPhysical s = mutualPresent rows := by
    funext d
    unfold mutualPresentPhysical mutualPresent
    rw [hrows.map]
    cases rows d.signature.«name» <;> simp
  simpa only [predEq, show (0#usize).val = 0 from rfl, Nat.zero_add] using exactCount

private def modelSafety : declaration.Safety → Model.Safety
  | .Safe => .safe
  | .Unsafe => .unsafe
  | .Partial => .partial

private def MutualMatches (s : parse.Input) (raw : declaration.MutualDefinition) (d : Model.MutualDef) : Prop :=
  DenotesName s raw.signature.«name» d.sig.name ∧
  List.Forall₂ (DenotesName s) raw.signature.params.val d.sig.params ∧
  DenotesTerm s raw.signature.ty d.sig.type ∧ DenotesTerm s raw.value d.value ∧ hintsOfRaw raw.hints = d.hints

private theorem equal_clone_signature {sig sig' : declaration.Signature}
    (h : declaration.Signature.Insts.CoreCloneClone.clone sig = .ok sig') : sig' = sig := by
  unfold declaration.Signature.Insts.CoreCloneClone.clone at h
  simp only [lift, core.clone.impls.CloneU32.clone, bind_ok] at h
  obtain ⟨v, hclone, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have same : v.val = sig.params.val := by
    unfold alloc.vec.CloneVec.clone at hclone
    obtain ⟨sl, read, hclone⟩ := bind_eq_ok hclone
    cases Result.ok_injective hclone
    have spec := Slice.clone_spec (s := sig.params.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [read, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  have hv : v = sig.params :=
    congrArg (fun sl : Slice U32 => (⟨sl⟩ : alloc.vec.Vec U32)) (Slice.ext _ _ same)
  rw [hv]

private theorem equal_present_definition {s : parse.Input} {k : Model.K} {g : RepGhost}
    {raw : declaration.MutualDefinition} {sf : declaration.Safety} {ans : Bool}
    (hrep : RedeclarationFacts s k g) (present : mutualPresent g.rows raw = true)
    (h : declaration.identical.Input.identical_redeclaration s
      (.Definition raw.signature raw.value raw.hints sf) = .ok (.Ok ans)) :
    ∃ d : Model.MutualDef, MutualMatches s raw d ∧
      ∃ r, Model.findRow k.entries d.sig.name = some r ∧
        Model.SingleIdentical k.entries (.definition d.sig d.value d.hints (modelSafety sf)) r := by
  obtain ⟨hp, hrows⟩ := hrep
  rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
  simp only [env.Environment.impl.decls, lift, bind_ok, alloc.sync.Arc.deref] at h
  peel h as ⟨entry, read⟩
  change lookupDeclInMap s.env.decls raw.signature.«name» = .ok entry at read
  rw [hrows.envRows.map] at read
  have slot := Result.ok_injective read
  rw [mutualPresent, slot] at present
  cases entry with
  | none => cases present
  | some old =>
    obtain ⟨hidden, _, h⟩ := bind_eq_ok h
    cases hidden
    case true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    rw [ite_eq_right Bool.false_ne_true] at h
    peel h as ⟨eq, fresh⟩
    peel h as ⟨step, signature⟩
    obtain ⟨same, eq'⟩ := step
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨ret, answer⟩, decideCall, h⟩ := bind_eq_ok h
    have yes : answer = true := by
      by_contra no
      simp only [Aeneas.Std.uncurry_apply_pair, no, ↓reduceIte] at h
      unwind h
      cases Result.ok_injective h
    subst answer
    have success : ∃ value hints other,
        same = true ∧ old.kind = .Definition value hints ∧
        old.unsafe_ = (modelSafety sf == .unsafe) ∧ old.partial = (modelSafety sf == .partial) ∧
        declaration.identical.hints_equal raw.hints hints = .ok true ∧
        declaration.identical.Equal.expr eq' s.t raw.value value = .ok (true, other) := by
      cases sf <;> simp only [modelSafety] at decideCall ⊢
      all_goals unwind decideCall
      all_goals cases (Prod.mk.inj (Result.ok_injective decideCall)).2
      all_goals subst_vars
      all_goals exact ⟨_, _, _, rfl, by assumption, by assumption,
        by assumption, by assumption, by assumption⟩
    obtain ⟨value, hints, other, same, kind, unsafeEq, partialEq, hintEq, compare⟩ := success
    obtain ⟨r, found, den⟩ := equal_model_row hrows hp.keys slot
    obtain ⟨valid, _, _, transfer⟩ := equal_signature_sound_of_arenas hp (equal_default_inv fresh) (same ▸ signature)
    obtain ⟨valid', _, _, pair⟩ := equal_expr_sound hp.terms.store.terms.store valid compare
    have dkind := den.kind
    rw [kind] at dkind
    cases hk : r.kind <;> simp only [hk, DenotesKind] at dkind
    case definition mv mh =>
      obtain ⟨dv, dh⟩ := dkind
      let sig : Model.Signature := ⟨r.name, r.params, r.type⟩
      let d : Model.MutualDef := ⟨sig, mv, mh⟩
      obtain ⟨nameRead, paramsRead, tyRead⟩ := transfer sig (row_signature den)
      exact ⟨d, ⟨nameRead, paramsRead, tyRead, valid'.denotesTerm dv _ pair,
        (hints_equal_sound hintEq).trans dh⟩, r, found, ⟨rfl, rfl, rfl⟩, hk,
        den.unsafeEq.symm.trans unsafeEq, den.partialEq.symm.trans partialEq⟩

private theorem mutual_run_sound {s : parse.Input} {k : Model.K} {g : RepGhost}
    (hrep : RedeclarationFacts s k g) (sf : declaration.Safety)
    (iter : core.slice.iter.Iter declaration.MutualDefinition)
    (out : Unit ⊕ core.result.Result Bool (error_ast.Error error.Diagnostic))
    (h : declaration.identical.Input.identical_mutual_definitions_loop iter s sf = .ok out)
    (accepted : out = .inl () ∨ out = .inr (.Ok true))
    (hp : ∀ d ∈ sliceRest iter, mutualPresent g.rows d = true) :
      ∃ defs : List Model.MutualDef, List.Forall₂ (MutualMatches s) (sliceRest iter) defs ∧
        ∀ d ∈ defs, ∃ r, Model.findRow k.entries d.sig.name = some r ∧
          Model.SingleIdentical k.entries (.definition d.sig d.value d.hints (modelSafety sf)) r := by
  rw [declaration.identical.Input.identical_mutual_definitions_loop.eq_def] at h
  peel h as ⟨step, read⟩
  obtain ⟨item, it⟩ := step
  cases item with
  | none => rw [equal_next_nil read]; exact ⟨[], .nil, by simp⟩
  | some raw =>
    have rest := equal_next_cons read
    rw [rest] at hp ⊢
    peel h as ⟨copied, clone⟩
    obtain rfl := equal_clone_signature clone
    peel h as ⟨b, substantive⟩
    cases b with
    | Err e =>
      cases Result.ok_injective h
      rcases accepted with bad | bad <;> cases bad
    | Ok yes =>
      obtain ⟨d, den, row⟩ := equal_present_definition hrep (hp raw List.mem_cons_self) substantive
      obtain ⟨tail, tailDen, tailRows⟩ := mutual_run_sound hrep sf it _ h accepted (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      refine ⟨d :: tail, .cons den tailDen, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact row
      · exact tailRows _ hx
termination_by (sliceRest iter).length
decreasing_by rw [rest]; simp

private theorem mutual_names_match {s : parse.Input}
    {raw : List declaration.MutualDefinition} {model : List Model.MutualDef}
    (h : List.Forall₂ (MutualMatches s) raw model) :
    List.Forall₂ (DenotesName s) (raw.map (·.signature.«name»)) (model.map (·.sig.name)) := by
  induction h with
  | nil => exact .nil
  | cons h ht ih => exact .cons h.1 ih

private theorem identical_mutual_definitions_checked {s : parse.Input} {k : Model.K} {g : RepGhost}
    {defs : Slice declaration.MutualDefinition} {rawSf : declaration.Safety}
    (hrep : RedeclarationFacts s k g)
    (hcall : declaration.identical.Input.identical_mutual_definitions s defs rawSf =
      .ok (.Ok true)) :
    ∃ mDefs : List Model.MutualDef, List.Forall₂ (MutualMatches s) defs.val mDefs ∧
      Model.Identical k.entries (.mutualDefs mDefs (modelSafety rawSf)) := by
  rw [declaration.identical.Input.identical_mutual_definitions.eq_def] at hcall
  peel hcall as ⟨index, inNames⟩
  peel hcall as ⟨mapped, map⟩
  peel hcall as ⟨names, collect⟩
  have exactNames := collect_map_slice (g := fun d : declaration.MutualDefinition => d.signature.«name»)
    (fun c d => ⟨c, rfl⟩) collect
  have mappedIndex : mapped.iter = index := by
    unfold core.iter.traits.iterator.Iterator.map.default at map
    cases Result.ok_injective map
    rfl
  rw [mappedIndex, equal_slice_iter inNames] at exactNames
  peel hcall as ⟨hasDup, checkDup⟩
  cases hasDup with
  | true =>
    simp only [↓reduceIte] at hcall
    peel hcall as ⟨err, _ignored⟩
    cases Result.ok_injective hcall
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    have noDup := has_duplicates_false checkDup
    peel hcall as ⟨scan, scanRead⟩
    peel hcall as ⟨filtered, filterRead⟩
    peel hcall as ⟨count, counted⟩
    have f : filtered = ⟨scan, s⟩ := by
      unfold core.iter.traits.iterator.Iterator.filter.default at filterRead
      exact (Result.ok_injective filterRead).symm
    subst filtered
    simp only [counted, bind_ok] at hcall
    have rep := hrep
    obtain ⟨hp, hrows⟩ := hrep
    have size := count_mutual_present hrows.envRows counted
    rw [equal_slice_iter scanRead] at size
    by_cases zero : count = 0#usize
    · rw [ite_eq_left zero] at hcall
      cases Result.ok_injective hcall
    · rw [ite_eq_right zero] at hcall
      by_cases missing : count < Slice.len defs
      · rw [ite_eq_left missing] at hcall
        peel hcall as ⟨err, _ignored⟩
        cases Result.ok_injective hcall
      · rw [ite_eq_right missing] at hcall
        peel hcall as ⟨iter, start⟩
        peel hcall as ⟨result, settled⟩
        have accepted : result = .inl () ∨ result = .inr (.Ok true) := by
          cases result with
          | inl u => exact .inl (by cases u; rfl)
          | inr r => cases Result.ok_injective hcall; exact .inr rfl
        have ge : defs.val.length ≤ count.val := Nat.le_of_not_gt missing
        have hfilter : defs.val.filter (mutualPresent g.rows) = defs.val :=
          List.Sublist.eq_of_length_le List.filter_sublist (size ▸ ge)
        have all : ∀ d ∈ sliceRest iter, mutualPresent g.rows d = true := by
          rw [equal_slice_into_iter start]
          intro d hd
          exact (List.mem_filter.mp (show d ∈ defs.val.filter (mutualPresent g.rows) by rwa [hfilter])).2
        obtain ⟨model, den, rows⟩ := mutual_run_sound rep rawSf _ _ settled accepted all
        rw [equal_slice_into_iter start] at den
        have related := mutual_names_match den
        have rawUnique : (defs.val.map (·.signature.«name»)).Nodup := by
          rw [← exactNames]
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using noDup
        have rawNonempty : defs.val ≠ [] := by
          intro nil
          apply zero
          apply UScalar.eq_of_val_eq
          simp [nil] at size
          exact size
        have modelNonempty : model ≠ [] := by
          intro nil
          have len := den.length_eq
          rw [nil, List.length_nil] at len
          exact rawNonempty (List.length_eq_zero_iff.mp len)
        exact ⟨model, den, modelNonempty, DenotesName.nodup hp.keys related rawUnique, rows⟩

/-- `identical_mutual_definitions` returning `.Ok true` certifies that `defs` denotes a
`List Model.MutualDef` satisfying `Model.Identical k.entries (.mutualDefs mDefs sf)`. -/
theorem identical_mutual_definitions_sound_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {defs : Slice declaration.MutualDefinition} {rawSf : declaration.Safety}
    (hrep : RedeclarationFacts s k g)
    (hcall : declaration.identical.Input.identical_mutual_definitions s defs rawSf =
      .ok (.Ok true)) :
    let sf : Model.Safety := match rawSf with
      | .Safe => .safe | .Unsafe => .unsafe | .Partial => .partial
    ∃ mDefs : List Model.MutualDef,
      List.Forall₂ (fun (rd : declaration.MutualDefinition) (md : Model.MutualDef) =>
        DenotesName s rd.signature.«name» md.sig.name ∧
        List.Forall₂ (DenotesName s) rd.signature.params.val md.sig.params ∧
        DenotesTerm s rd.signature.ty md.sig.type ∧
        DenotesTerm s rd.value md.value ∧
        hintsOfRaw rd.hints = md.hints)
        defs.val mDefs ∧
      Model.Identical k.entries (.mutualDefs mDefs sf) := by
  have checked := identical_mutual_definitions_checked hrep hcall
  cases rawSf <;> exact checked

theorem equal_signature_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {eq eq' : declaration.identical.Equal} {rawSig : declaration.Signature} {old : env.Decl}
    (hp : RepPhysFailed s rows) (hinv : EqualInv s.t eq)
    (hcall : declaration.identical.Equal.signature eq s rawSig old = .ok (true, eq')) :
    EqualInv s.t eq' ∧
    rawSig.«name» = old.«name» ∧
    rawSig.params.val = old.params.val ∧
    ∀ sig, DenotesSig s old sig →
      DenotesName s rawSig.«name» sig.name ∧
      List.Forall₂ (DenotesName s) rawSig.params.val sig.params ∧
      DenotesTerm s rawSig.ty sig.type :=
  equal_signature_sound_of_arenas hp.denotationArenas hinv hcall

theorem fingerprints_expr_denotes {s : parse.Input} {rows : U32 → Option env.Decl}
    {fp₀ fp' : declaration.identical.Fingerprints} {e : U32} {f : U128}
    (hp : RepPhysFailed s rows)
    (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok fp₀)
    (hcall : declaration.identical.Fingerprints.expr fp₀ s e = .ok (.Ok f, fp')) :
    ∃ tm, DenotesTerm s e tm :=
  fingerprints_expr_denotes_of_arenas hp.denotationArenas hdef hcall

theorem identical_constructor_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {eq eq' : declaration.identical.Equal} {c : declaration.Constructor}
    {parent blockParams : U32}
    (hrep : Rep s k g ctr) (hinv : EqualInv s.t eq)
    (hcall : declaration.identical.Input.identical_constructor s eq c parent blockParams =
      .ok (.Ok (), eq')) :
    EqualInv s.t eq' ∧
    ∃ (sig : Model.Signature) (rc : Model.Row) (pNm : Model.Name),
      DenotesName s c.signature.«name» sig.name ∧
      List.Forall₂ (DenotesName s) c.signature.params.val sig.params ∧
      DenotesTerm s c.signature.ty sig.type ∧
      DenotesName s parent pNm ∧
      Model.findRow k.entries sig.name = some rc ∧
      Model.SigEq sig rc ∧
      rc.partialFlag = false ∧
      rc.unsafeFlag = c.unsafe_ ∧
      rc.kind = .ctor pNm blockParams.val c.fields.val :=
  identical_constructor_sound_of_facts (RedeclarationFacts.of_rep hrep) hinv hcall

theorem identical_type_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {eq eq' : declaration.identical.Equal} {i : declaration.Inductive}
    {blockParams : U32} {names : alloc.vec.Vec U32} {mNames : List Model.Name}
    (hrep : Rep s k g ctr) (hinv : EqualInv s.t eq)
    (hnames : List.Forall₂ (DenotesName s) names.val mNames)
    (hcall : declaration.identical.Input.identical_type s eq i blockParams names =
      .ok (.Ok (), eq')) :
    EqualInv s.t eq' ∧
    ∃ (sig : Model.Signature) (ctors : List Model.CtorDecl) (r : Model.Row),
      DenotesName s i.signature.«name» sig.name ∧
      List.Forall₂ (DenotesName s) i.signature.params.val sig.params ∧
      DenotesTerm s i.signature.ty sig.type ∧
      List.Forall₂ (fun (rc : declaration.Constructor) (mc : Model.CtorDecl) =>
        DenotesName s rc.signature.«name» mc.sig.name ∧
        List.Forall₂ (DenotesName s) rc.signature.params.val mc.sig.params ∧
        DenotesTerm s rc.signature.ty mc.sig.type ∧
        rc.fields.val = mc.fields ∧ rc.unsafe_ = mc.unsafeFlag)
        i.constructors.val ctors ∧
      Model.findRow k.entries sig.name = some r ∧
      Model.SigEq sig r ∧ r.partialFlag = false ∧ r.unsafeFlag = i.unsafe_ ∧
      (∃ rec refl nst res idx,
        r.kind = .former blockParams.val i.indices.val (ctors.map (·.sig.name))
          rec refl nst mNames res idx) ∧
      ∀ c ∈ ctors, ∃ rc, Model.findRow k.entries c.sig.name = some rc ∧
        Model.SigEq c.sig rc ∧ rc.partialFlag = false ∧ rc.unsafeFlag = c.unsafeFlag ∧
        rc.kind = .ctor sig.name blockParams.val c.fields :=
  identical_type_sound_of_facts (RedeclarationFacts.of_rep hrep) hinv hnames hcall

theorem identical_block_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_block s block = .ok (.Ok true)) :
    ∃ types : List Model.IndDecl,
      List.Forall₂ (fun (ri : declaration.Inductive) (mi : Model.IndDecl) =>
        DenotesName s ri.signature.«name» mi.sig.name ∧
        List.Forall₂ (DenotesName s) ri.signature.params.val mi.sig.params ∧
        DenotesTerm s ri.signature.ty mi.sig.type ∧
        ri.indices.val = mi.indices ∧
        List.Forall₂ (fun (rc : declaration.Constructor) (mc : Model.CtorDecl) =>
          DenotesName s rc.signature.«name» mc.sig.name ∧
          List.Forall₂ (DenotesName s) rc.signature.params.val mc.sig.params ∧
          DenotesTerm s rc.signature.ty mc.sig.type ∧
          rc.fields.val = mc.fields ∧ rc.unsafe_ = mc.unsafeFlag)
          ri.constructors.val mi.ctors ∧
        ri.unsafe_ = mi.unsafeFlag)
        block.types.val types ∧
      Model.Identical k.entries (.inductive block.params.val types) :=
  identical_block_sound_of_facts (RedeclarationFacts.of_rep hrep) hcall

theorem identical_mutual_definitions_sound {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {defs : Slice declaration.MutualDefinition} {rawSf : declaration.Safety}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_mutual_definitions s defs rawSf =
      .ok (.Ok true)) :
    let sf : Model.Safety := match rawSf with
      | .Safe => .safe | .Unsafe => .unsafe | .Partial => .partial
    ∃ mDefs : List Model.MutualDef,
      List.Forall₂ (fun (rd : declaration.MutualDefinition) (md : Model.MutualDef) =>
        DenotesName s rd.signature.«name» md.sig.name ∧
        List.Forall₂ (DenotesName s) rd.signature.params.val md.sig.params ∧
        DenotesTerm s rd.signature.ty md.sig.type ∧
        DenotesTerm s rd.value md.value ∧
        hintsOfRaw rd.hints = md.hints)
        defs.val mDefs ∧
      Model.Identical k.entries (.mutualDefs mDefs sf) :=
  identical_mutual_definitions_sound_of_facts (RedeclarationFacts.of_rep hrep) hcall

end Layered.Stateful

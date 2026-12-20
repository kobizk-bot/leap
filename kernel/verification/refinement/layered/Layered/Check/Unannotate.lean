import Layered.Check.ExposeHead

/-!
# Stripping Gadget Annotations (`inductive::unannotated`)

`unannotated` peels leading applications of the block's gadget constants off a field domain: a unary
gadget `u a` becomes `a` and a binary gadget `b x y` becomes `x`. It reads the term store and
changes only the checker's gadget cache.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- `raw'` is `raw` with leading gadget annotations stripped. -/
inductive Unannotates (unary binary : List (Option U32)) : RawTerm → RawTerm → Prop
  | done {r : RawTerm} : (∀ n us a, r = .app (.const n us) a → some n ∉ unary) →
      (∀ n us x y, r = .app (.app (.const n us) x) y → some n ∉ binary) →
      Unannotates unary binary r r
  | unary {n : U32} {us : List U32} {a r' : RawTerm} : some n ∈ unary →
      Unannotates unary binary a r' → Unannotates unary binary (.app (.const n us) a) r'
  | binary {n : U32} {us : List U32} {x y r' : RawTerm} : some n ∈ binary →
      Unannotates unary binary x r' → Unannotates unary binary (.app (.app (.const n us) x) y) r'

theorem contains_option_u32 {s : Slice (Option U32)} {x : Option U32}
    (h : core.slice.Slice.contains
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) s x = Result.ok true) :
    x ∈ s.val := by
  unfold core.slice.Slice.contains at h
  generalize s.val = l at h
  induction l with
  | nil =>
    have h' : (Result.ok false : Result Bool) = Result.ok true := h
    cases Result.ok_injective h'
  | cons y l ih =>
    simp only [List.anyM] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      have hxy : x = y := by
        cases x <;> cases y <;>
          simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU32]
      exact hxy ▸ List.mem_cons_self
    | false => exact List.mem_cons_of_mem _ (ih h)

private theorem not_contains_option_u32 {s : Slice (Option U32)} {x : Option U32}
    (h : core.slice.Slice.contains
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) s x = Result.ok false) :
    x ∉ s.val := by
  unfold core.slice.Slice.contains at h
  generalize s.val = l at h
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.anyM] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true => cases Result.ok_injective h
    | false =>
      rintro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · cases x <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
      · exact ih h hm

private theorem raw_view_shape {s : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    {r : RawTerm} (hw : TermStoreWF s) (h : scope_backend.Storage.view_node s e = Result.ok nv)
    (hr : RawTermDenotes (termCell s) e r) :
    (∀ f a, r = .app f a → ∃ x y, nv = .App x y) ∧
    (∀ n us, r = .const n us → ∃ b, nv = .Const n b) := by
  constructor
  · rintro f a rfl
    cases hr with
    | app hc _ _ =>
      have hv := view_node_cell hw.packed hw.extra h hc
      cases nv <;> simp_all
  · rintro n us rfl
    cases hr with
    | const hc =>
      have hv := view_node_cell hw.packed hw.extra h hc
      cases nv <;> simp_all
      obtain ⟨_, _, _, _, _, he, _⟩ := hv
      exact he.symm

/-- `inductive::unannotated` loop (`inductive.rs:403-425`). -/
theorem unannotated_loop_ok :
    ∀ (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store)
      (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (Std.U32 × (Option Std.U32)))
      (v2 : alloc.vec.Vec (Std.U32 × Std.U32)) (t1 : table.Table nbe.V) (t2 : table.Table nbe.V)
      (v3 : alloc.vec.Vec (Option nbe.V)) (i : Std.U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool)
      (b1 : Bool) (nativeMode : nbe.Native) (wanted : Option Std.U32) (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U32) (b2 : limits.Budget)
      (a : nbe.reduction.Admission) (b3 : Bool) (i4 : Std.U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o1 : Option Std.U32) (b4 : Bool) (fl : Option nbe.Failure) (g : inductive.Gadgets) (ty : Std.U32) (gadgets : inductive.Gadgets)
      (e1 : Std.U32) (r : U32),
      inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o1 b4 fl g ty
        gadgets e1 = Result.ok r →
      TermStoreWF t.scope → ∀ raw, RawTermDenotes (termCell t.scope) e1 raw →
        ∃ raw', RawTermDenotes (termCell t.scope) r raw' ∧
          Unannotates gadgets.unary.val gadgets.binary.val raw raw' := by
  partial_induct inductive.unannotated_loop
  intro loop ih t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3 i4
    v4 threshold region fps keys closures o1 b4 fl g ty gadgets e1 r h hw raw hr
  have hstop : e1 = r → Unannotates gadgets.unary.val gadgets.binary.val raw raw → ∃ raw', RawTermDenotes (termCell t.scope) r raw' ∧
      Unannotates gadgets.unary.val gadgets.binary.val raw raw' := fun h hu => ⟨raw, h ▸ hr, hu⟩
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  peel h as ⟨nv, hview⟩
  obtain ⟨n, hc⟩ := rawTermDenotes_cell hr
  have hv := view_node_cell hw.packed hw.extra hview hc
  have shape := raw_view_shape hw hview hr
  cases nv <;> try (
    simp only [bind_ok] at h
    apply hstop (Result.ok_injective h)
    apply Unannotates.done
    · intro n us a he; obtain ⟨_, _, hbad⟩ := shape.1 _ _ he; cases hbad
    · intro n us x y he; obtain ⟨_, _, hbad⟩ := shape.1 _ _ he; cases hbad)
  case App f arg =>
    subst n
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    simp only [Aeneas.Std.bind_assoc] at h
    peel h as ⟨vf, hviewF⟩
    obtain ⟨nf, hcf⟩ := rawTermDenotes_cell hf
    have hvf := view_node_cell hw.packed hw.extra hviewF hcf
    have shape := raw_view_shape hw hviewF hf
    cases vf <;> try (
      simp only [bind_ok] at h
      apply hstop (Result.ok_injective h)
      apply Unannotates.done
      · intro n us a he; obtain ⟨_, hbad⟩ := shape.2 _ _ (RawTerm.app.inj he).1; cases hbad
      · intro n us x y he; obtain ⟨_, _, hbad⟩ := shape.1 _ _ (RawTerm.app.inj he).1; cases hbad)
    case Const owner empty =>
      obtain ⟨_, _, us, _, _, _, rfl, _⟩ := hvf
      have he := raw_inv hcf hf
      change rf = .const owner (UniverseArgs.toList us) at he
      subst rf
      peel h as ⟨hit, hhit⟩
      cases hit with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
        have hno := not_contains_option_u32 hhit
        rw [Array.val_to_slice] at hno
        apply hstop (Result.ok_injective h)
        exact .done (by rintro _ _ _ he; cases he; exact hno) (by rintro _ _ _ _ he; cases he)
      | true =>
        have hmem := contains_option_u32 hhit
        rw [Array.val_to_slice] at hmem
        simp only [↓reduceIte, bind_ok] at h
        unwind h
        obtain ⟨raw', hr', hu⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw _ ha
        exact ⟨raw', hr', .unary hmem hu⟩
    case App g1 arg1 =>
      subst nf
      obtain ⟨rg, rb, rfl, hg, hb⟩ := raw_inv hcf hf
      simp only [Aeneas.Std.bind_assoc] at h
      peel h as ⟨vg, hviewG⟩
      obtain ⟨ng, hcg⟩ := rawTermDenotes_cell hg
      have hvg := view_node_cell hw.packed hw.extra hviewG hcg
      have shape := raw_view_shape hw hviewG hg
      cases vg <;> try (
        simp only [bind_ok] at h
        apply hstop (Result.ok_injective h)
        apply Unannotates.done
        · intro n us a he; cases he
        · intro n us x y he; obtain ⟨_, hbad⟩ := shape.2 _ _ (RawTerm.app.inj (RawTerm.app.inj he).1).1; cases hbad)
      case Const owner empty =>
        obtain ⟨_, _, us, _, _, _, rfl, _⟩ := hvg
        have he := raw_inv hcg hg
        change rg = .const owner (UniverseArgs.toList us) at he
        subst rg
        peel h as ⟨hit, hhit⟩
        cases hit with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
          have hno := not_contains_option_u32 hhit
          rw [Array.val_to_slice] at hno
          apply hstop (Result.ok_injective h)
          exact .done (by rintro _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he; exact hno)
        | true =>
          have hmem := contains_option_u32 hhit
          rw [Array.val_to_slice] at hmem
          simp only [↓reduceIte, bind_ok] at h
          unwind h
          obtain ⟨raw', hr', hu⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw _ hb
          exact ⟨raw', hr', .binary hmem hu⟩

/-- `inductive::unannotated` (`inductive.rs:403-425`): the result strips gadget annotations off the
domain, and only the checker's gadget cache changes. -/
theorem unannotated_ok {ck ck' : check.Checker} {ty e : U32} (hw : TermStoreWF ck.en.t.scope)
    (h : inductive.unannotated ck ty = Result.ok (e, ck')) :
    ∃ g : inductive.Gadgets, ck' = { ck with gadgets := some g } ∧ (∀ g0, ck.gadgets = some g0 → g = g0) ∧
      (ck.gadgets = none → inductive.Gadgets.find ck.en.t ck.en.env ck.en.context = Result.ok g) ∧
      ∀ raw, RawTermDenotes (termCell ck.en.t.scope) ty raw →
        ∃ raw', RawTermDenotes (termCell ck.en.t.scope) e raw' ∧
          Unannotates g.unary.val g.binary.val raw raw' := by
  unfold inductive.unannotated at h
  obtain ⟨⟨g, gadgets⟩, hg, h⟩ := bind_eq_ok h
  have hgg : gadgets = g ∧ (∀ g0, ck.gadgets = some g0 → g = g0) ∧
      (ck.gadgets = none → inductive.Gadgets.find ck.en.t ck.en.env ck.en.context = ok g) := by
    split at hg
    · rename_i hn
      obtain ⟨g1, hf, hg⟩ := bind_eq_ok hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      exact ⟨rfl, fun g0 h0 => (by rw [hn] at h0; cases h0), fun _ => hf⟩
    · rename_i g1 hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      exact ⟨rfl, fun g0 h0 => (by rw [hs] at h0; exact Option.some.inj h0), fun h0 => (by rw [hs] at h0; cases h0)⟩
  obtain ⟨hgg, hsome, hnone⟩ := hgg
  subst hgg
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨gadgets, rfl, hsome, hnone, fun raw hraw =>
    unannotated_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hw raw hraw⟩


private theorem gadget_view_grow {a b : scope_backend.Storage} {e : U32} {view : scope_backend.NodeView}
    (hwa : TermStoreWF a) (hwb : TermStoreWF b)
    (grow : TermArenasExtend a b) (read : scope_backend.Storage.view_node a e = .ok view) :
    scope_backend.Storage.view_node b e = .ok view := by
  simp only [scope_backend.Storage.view_node.eq_def, lift, bind_ok] at read ⊢
  obtain ⟨pn, packed, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  have packed' : scope_backend.Storage.packed_uncached b (UScalar.cast .Usize e) = .ok pn :=
    hwb.packed.packed_uncached_of_arenaCell (grow.packed _ _ (hwa.packed.arenaCell_of_packed_uncached packed))
  rw [packed', bind_ok]
  simp only [scope_backend.Storage.view_packed.eq_def, scope_backend.PackedNode.decode_view.eq_def] at read ⊢
  cases kind : pn.kind <;> rw [kind] at read <;> try exact read
  all_goals
    simp only [scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once,
      lift, bind_ok] at read ⊢
    obtain ⟨data, extra, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
    have extra' : scope_backend.Storage.extra_uncached b (UScalar.cast .Usize pn.b) = .ok data :=
      hwb.extra.extra_uncached_of_arenaCell (grow.extra _ _ (hwa.extra.arenaCell_of_extra_uncached extra))
    rw [extra', bind_ok]
    exact read

private theorem gadget_call_grow {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {text : Str} {binary : Bool} {o : Option U32}
    (hwa : TermStoreWF t.scope) (hwb : TermStoreWF t'.scope)
    (nodes : TermArenasExtend t.scope t'.scope) (levels : ArenaExtends t.u.levels t'.u.levels)
    (read : inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
      (ev, ctx, t) (text, binary) = .ok o) :
    inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
      (ev, ctx, t') (text, binary) = .ok o := by
  erw [inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call.eq_def] at read ⊢
  dsimp! only at read ⊢
  simp only [
    term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at read ⊢
  obtain ⟨nm, resolve, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  rw [resolve, bind_ok]
  cases nm <;> try exact read
  dsimp only at read ⊢
  obtain ⟨m, hm, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  obtain ⟨d, hd, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  rw [hm, bind_ok, hd, bind_ok]
  cases d <;> try exact read
  rename_i decl
  dsimp only at read ⊢
  cases kind : (alloc.sync.Arc.deref decl).kind <;> rw [kind] at read <;> try exact read
  dsimp only at read ⊢
  obtain ⟨hidden, hh, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  rw [hh, bind_ok]
  iterate 4
    split at read
    · rename_i yes; rw [ite_eq_left yes]; exact read
    rename_i no
    rw [ite_eq_right no]
  obtain ⟨v, hv, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  rw [gadget_view_grow hwa hwb nodes hv, bind_ok]
  cases v <;> try exact read
  dsimp only at read ⊢
  obtain ⟨dom, hdom, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  rw [gadget_view_grow hwa hwb nodes hdom, bind_ok]
  cases dom <;> try exact read
  dsimp only at read ⊢
  rename_i l
  obtain ⟨level, hl, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  have hl' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord t'.u.levels (UScalar.cast .Usize l) = .ok level :=
    arena_index_of_cell (levels _ _ (arenaCell_of_index hl))
  rw [hl', bind_ok]
  obtain ⟨matchesParam, matched, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
  rw [matched, bind_ok]
  cases matchesParam <;> simp only [Bool.false_eq_true, ↓reduceIte] at read ⊢
  · exact read
  cases binary <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at read ⊢
  · obtain ⟨last, hlast, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
    rw [gadget_view_grow hwa hwb nodes hlast, bind_ok]
    exact read
  · obtain ⟨body, hb, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
    obtain ⟨middle, hmid, hb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
    rw [gadget_view_grow hwa hwb nodes hmid, bind_ok, hb, bind_ok]
    cases body <;> try exact read
    dsimp only at read ⊢
    obtain ⟨last, hlast, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
    rw [gadget_view_grow hwa hwb nodes hlast, bind_ok]
    exact read

theorem gadgets_find_grow {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {g : inductive.Gadgets} (hwa : TermStoreWF t.scope) (hwb : TermStoreWF t'.scope)
    (nodes : TermArenasExtend t.scope t'.scope)
    (levels : ArenaExtends t.u.levels t'.u.levels)
    (read : inductive.Gadgets.find t ev ctx = .ok g) :
    inductive.Gadgets.find t' ev ctx = .ok g := by
  unfold inductive.Gadgets.find at read ⊢
  iterate 4
    obtain ⟨_, call, read⟩ := Leap.Refinement.Fixpoint.bind_eq_ok read
    rw [gadget_call_grow hwa hwb nodes levels call, bind_ok]
  exact read

/-- Within a fixed environment and context, a checker keeps its cache or fills an empty
cache with the gadgets found in the extended arenas. -/
def GadgetsStep (c d : check.Checker) : Prop :=
  d.gadgets = c.gadgets ∨ (c.gadgets = none ∧ ∃ g, d.gadgets = some g ∧
    inductive.Gadgets.find d.en.t d.en.env d.en.context = .ok g)

theorem GadgetsStep.keep {c d : check.Checker} (h : GadgetsStep c d)
    {g : inductive.Gadgets} (hc : c.gadgets = some g) : d.gadgets = some g := by
  rcases h with eq | ⟨hn, _⟩
  · exact eq.trans hc
  · rw [hn] at hc; cases hc

theorem GadgetsStep.trans {c d e : check.Checker} (h : GadgetsStep c d) (k : GadgetsStep d e)
    (hwd : TermStoreWF d.en.t.scope) (hwe : TermStoreWF e.en.t.scope)
    (nodes : TermArenasExtend d.en.t.scope e.en.t.scope)
    (levels : ArenaExtends d.en.t.u.levels e.en.t.u.levels)
    (env : e.en.env = d.en.env) (ctx : e.en.context = d.en.context) : GadgetsStep c e := by
  rcases h with eq | ⟨hn, g, hg, read⟩
  · unfold GadgetsStep at k ⊢
    rwa [eq] at k
  · refine .inr ⟨hn, g, k.keep hg, ?_⟩
    rw [env, ctx]
    exact gadgets_find_grow hwd hwe nodes levels read

theorem GadgetsStep.of_call {c d : check.Checker} {g : inductive.Gadgets}
    (hs : ∀ g₀, c.gadgets = some g₀ → g = g₀)
    (hn : c.gadgets = none → inductive.Gadgets.find c.en.t c.en.env c.en.context = .ok g)
    (hd : d.gadgets = some g)
    (hwc : TermStoreWF c.en.t.scope) (hwd : TermStoreWF d.en.t.scope)
    (nodes : TermArenasExtend c.en.t.scope d.en.t.scope)
    (levels : ArenaExtends c.en.t.u.levels d.en.t.u.levels)
    (env : d.en.env = c.en.env) (ctx : d.en.context = c.en.context) : GadgetsStep c d := by
  cases hc : c.gadgets with
  | some g₀ => exact .inl (by rw [hd, hs g₀ hc, hc])
  | none =>
    refine .inr ⟨hc, g, hd, ?_⟩
    rw [env, ctx]
    exact gadgets_find_grow hwc hwd nodes levels (hn hc)

/-- A gadget `n` with Lean's canonical definition over the rows `rows` and the terms `t`: a safe
definition with one universe parameter `p` whose value is `fun (α : Sort p) => α` or, for a binary
gadget, `fun (α : Sort p) _ => α`. -/
def GadgetOK (t : term.Terms) (rows : U32 → Option env.Decl) (binary : Bool) (n : U32) : Prop :=
  ∃ (d : env.Decl) (value : U32) (hints : env.Hints) (sort body l p : U32),
    rows n = some d ∧ d.kind = .Definition value hints ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    d.params.val = [p] ∧ termCell t.scope value.val = some (.Lam sort body) ∧
    termCell t.scope sort.val = some (.«Sort» l) ∧ arenaCell t.u.levels l.val = some (.Param p) ∧
    (binary = false → termCell t.scope body.val = some (.Bound 0#u32)) ∧
    (binary = true → ∃ a b, termCell t.scope body.val = some (.Lam a b) ∧
      termCell t.scope b.val = some (.Bound 1#u32))

/-- The gadgets of `Gadgets::find` all have Lean's canonical definitions. -/
def GadgetsOK (t : term.Terms) (rows : U32 → Option env.Decl) (g : inductive.Gadgets) : Prop :=
  (∀ n, some n ∈ g.unary.val → GadgetOK t rows false n) ∧ (∀ n, some n ∈ g.binary.val → GadgetOK t rows true n)

theorem GadgetOK.mono {t t' : term.Terms} {rows rows' : U32 → Option env.Decl} {binary : Bool} {n : U32}
    (h : GadgetOK t rows binary n) (hn : TermArenasExtend t.scope t'.scope)
    (hl : ArenaExtends t.u.levels t'.u.levels) (hsub : ∀ m d, rows m = some d → rows' m = some d) :
    GadgetOK t' rows' binary n := by
  obtain ⟨d, value, hints, sort, body, l, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨d, value, hints, sort, body, l, p, hsub _ _ h1, h2, h3, h4, h5, hn.cells _ _ h6, hn.cells _ _ h7, hl _ _ h8,
    fun hb => hn.cells _ _ (h9 hb), fun hb => (h10 hb).imp fun _ ⟨b, hb1, hb2⟩ => ⟨b, hn.cells _ _ hb1, hn.cells _ _ hb2⟩⟩

/-- One lookup of `Gadgets::find` (`inductive.rs:363-391`): a found gadget has its canonical definition. -/
theorem gadget_find_call_ok {e : env.Environment} {ctx : synthetic.Context} {t : term.Terms}
    {rows : U32 → Option env.Decl} {nm : Str} {binary : Bool} {n : U32}
    (hw : TermStoreWF t.scope) (hrows : EnvRows e rows)
    (h : inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call (e, ctx, t)
      (nm, binary) = Result.ok (some n)) : GadgetOK t rows binary n := by
  delta inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call at h
  obtain ⟨o, -, h1⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h1
  | some val =>
  simp only [env.Environment.impl.decls, bind_ok] at h1
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  have hm := hrows.map val
  unfold lookupDeclInMap at hm
  rw [show alloc.sync.Arc.deref e.decls = e.decls from rfl, hm] at ho1
  cases Result.ok_injective ho1
  cases hr : rows val with
  | none => rw [hr] at h2; cases Result.ok_injective h2
  | some d =>
  rw [hr] at h2
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h2
  cases hk : d.kind with
  | Definition value hints =>
    rw [hk] at h2
    simp only at h2
    obtain ⟨hidden, _, h2⟩ := bind_eq_ok h2
    split at h2
    · cases Result.ok_injective h2
    cases hu : d.unsafe_
    · cases hp : d.«partial»
      · simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h2
        split at h2
        · cases Result.ok_injective h2
        rename_i hlen
        have hlen1 : d.params.val.length = 1 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
          have := congrArg UScalar.val hlen
          simpa using this
        obtain ⟨p, hpv⟩ := List.length_eq_one_iff.mp hlen1
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h2
        simp only [bind_ok] at h2
        obtain ⟨nv, hnv, h3⟩ := bind_eq_ok h2
        have hcv := view_node_spec hw.packed hw.extra hnv
        cases nv with
        | Lam sort body =>
          simp only at h3
          obtain ⟨ns, hns, h4⟩ := bind_eq_ok h3
          have hcs := view_node_scalar_cell hw.packed hns
          cases ns with
          | «Sort» l =>
            simp only at h4
            obtain ⟨u, hu', h5⟩ := bind_eq_ok h4
            have hcl := arenaCell_of_index (α := level_ast.Univ) hu'
            rw [cast_usize_val] at hcl
            obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
            have hbp : b = true → u = .Param p := by
              intro hbt
              subst hbt
              cases u with
              | Param p' =>
                simp only at hb
                obtain ⟨i4, hi4, hb'⟩ := bind_eq_ok hb
                have h0 := Layered.Nbe.vec_index hi4
                rw [hpv] at h0
                have this : ([p] : List U32)[0]? = some i4 := h0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at this
                split at hb'
                · rename_i hpp; rw [hpp, this]
                · cases Result.ok_injective hb'
              | _ => cases Result.ok_injective hb
            cases b with
            | false => cases Result.ok_injective h6
            | true =>
              have hup := hbp rfl
              subst hup
              simp only [↓reduceIte] at h6
              obtain ⟨s1, hs1, h7⟩ := bind_eq_ok h6
              -- the body's final bound variable
              have hfin : ∀ body1 : U32, s1 = .inl body1 → val = n ∧
                  termCell t.scope body1.val = some (.Bound (core.convert.num.FromU32Bool.from binary)) := by
                intro body1 hs1e
                subst hs1e
                simp only at h7
                obtain ⟨n2, hn2, h8⟩ := bind_eq_ok h7
                have hc2 := view_node_scalar_cell hw.packed hn2
                cases n2 with
                | Bound i5 =>
                  simp only at h8
                  by_cases hi5 : i5 = core.convert.num.FromU32Bool.from binary
                  · simp only [hi5, ↓reduceIte, core.bool.Bool.then_some] at h8
                    exact ⟨Option.some.inj (Result.ok_injective h8), by rw [hc2, hi5]⟩
                  · simp [hi5, core.bool.Bool.then_some] at h8
                | _ => simp [core.bool.Bool.then_some] at h8
              cases binary with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                have hs1e := (Result.ok_injective hs1).symm
                obtain ⟨rfl, hb0⟩ := hfin body hs1e
                exact ⟨d, value, hints, sort, body, l, p, hr, hk, hu, hp, hpv, hcv, hcs, hcl,
                  fun _ => by rw [hb0]; rfl, (fun h => by cases h)⟩
              | true =>
                simp only [↓reduceIte] at hs1
                obtain ⟨nb, hnb, hs2⟩ := bind_eq_ok hs1
                have hcb := view_node_spec hw.packed hw.extra hnb
                cases nb with
                | Lam a1 b1 =>
                  have hs1e := (Result.ok_injective hs2).symm
                  obtain ⟨rfl, hb1⟩ := hfin b1 hs1e
                  exact ⟨d, value, hints, sort, body, l, p, hr, hk, hu, hp, hpv, hcv, hcs, hcl,
                    (fun h => by cases h), fun _ => ⟨a1, b1, hcb, by rw [hb1]; rfl⟩⟩
                | _ =>
                  have hs1e := (Result.ok_injective hs2).symm
                  subst hs1e
                  cases Result.ok_injective h7
          | _ => cases Result.ok_injective h4
        | _ => cases Result.ok_injective h3
      · simp [hu, hp] at h2
    · simp [hu] at h2
  | _ => rw [hk] at h2; simp at h2


/-- `Gadgets::find` (`inductive.rs:363-395`) finds only gadgets with Lean's canonical definitions. -/
theorem gadgets_find_ok {e : env.Environment} {ctx : synthetic.Context} {t : term.Terms}
    {rows : U32 → Option env.Decl} {g : inductive.Gadgets}
    (hw : TermStoreWF t.scope) (hrows : EnvRows e rows)
    (h : inductive.Gadgets.find t e ctx = Result.ok g) : GadgetsOK t rows g := by
  unfold inductive.Gadgets.find at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  obtain ⟨o2, ho2, h3⟩ := bind_eq_ok h2
  obtain ⟨o3, ho3, h4⟩ := bind_eq_ok h3
  cases Result.ok_injective h4
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hm : some n = o ∨ some n = o1 := by simpa [Array.make] using hn
    rcases hm with hm | hm
    · rw [← hm] at ho; exact gadget_find_call_ok hw hrows ho
    · rw [← hm] at ho1; exact gadget_find_call_ok hw hrows ho1
  · have hm : some n = o2 ∨ some n = o3 := by simpa [Array.make] using hn
    rcases hm with hm | hm
    · rw [← hm] at ho2; exact gadget_find_call_ok hw hrows ho2
    · rw [← hm] at ho3; exact gadget_find_call_ok hw hrows ho3


/-- The gadgets a checker caches have Lean's canonical definitions over the rows `rows` and the terms `t`. -/
def GadgetsInv (t : term.Terms) (rows : U32 → Option env.Decl) (gs : Option inductive.Gadgets) : Prop :=
  ∀ g, gs = some g → GadgetsOK t rows g

theorem GadgetsInv.mono {t t' : term.Terms} {rows : U32 → Option env.Decl} {gs : Option inductive.Gadgets}
    (h : GadgetsInv t rows gs) (hn : TermArenasExtend t.scope t'.scope)
    (hl : ArenaExtends t.u.levels t'.u.levels) : GadgetsInv t' rows gs := fun g hg =>
  let ⟨hu, hb⟩ := h g hg
  ⟨fun n hm => (hu n hm).mono hn hl (fun _ _ h => h), fun n hm => (hb n hm).mono hn hl (fun _ _ h => h)⟩

theorem GadgetsOK.mono {t t' : term.Terms} {rows : U32 → Option env.Decl} {g : inductive.Gadgets}
    (h : GadgetsOK t rows g) (hn : TermArenasExtend t.scope t'.scope)
    (hl : ArenaExtends t.u.levels t'.u.levels) : GadgetsOK t' rows g :=
  ⟨fun n hm => (h.1 n hm).mono hn hl (fun _ _ h => h), fun n hm => (h.2 n hm).mono hn hl (fun _ _ h => h)⟩

theorem GadgetsInv.of_eq {t t' : term.Terms} {rows : U32 → Option env.Decl} {gs gs' : Option inductive.Gadgets}
    (h : GadgetsInv t rows gs) (hgs : gs' = gs) (hn : TermArenasExtend t.scope t'.scope)
    (hl : ArenaExtends t.u.levels t'.u.levels) : GadgetsInv t' rows gs' := by
  subst hgs; exact h.mono hn hl

/-- The gadget set `inductive::unannotated` uses is canonical: the cached one, or the one `Gadgets::find`
returns over the checker's rows. -/
theorem gadgets_after {ck : check.Checker} {g : inductive.Gadgets} {rows : U32 → Option env.Decl}
    (hw : TermStoreWF ck.en.t.scope) (hrows : EnvRows ck.en.env rows)
    (hg : GadgetsInv ck.en.t rows ck.gadgets)
    (hsome : ∀ g0, ck.gadgets = some g0 → g = g0)
    (hnone : ck.gadgets = none → inductive.Gadgets.find ck.en.t ck.en.env ck.en.context = Result.ok g) :
    GadgetsInv ck.en.t rows (some g) := fun g' hg' => by
  cases Option.some.inj hg'
  cases hgs : ck.gadgets with
  | none => exact gadgets_find_ok hw hrows (hnone hgs)
  | some g0 => rw [hsome g0 hgs]; exact hg g0 hgs

/-- `inductive::unannotated` keeps the cached gadgets canonical: a cached gadget set is kept, and a
missing one is found by `Gadgets::find` over the checker's rows. -/
theorem unannotated_gadgets {ck ck' : check.Checker} {ty e : U32} {rows : U32 → Option env.Decl}
    (hrows : EnvRows ck.en.env rows) (hwn : TermStoreWF ck.en.t.scope)
    (hg : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.unannotated ck ty = Result.ok (e, ck')) :
    ∃ g, ck' = { ck with gadgets := some g } ∧ (∀ g0, ck.gadgets = some g0 → g = g0) ∧
      GadgetsInv ck.en.t rows (some g) ∧
      ∀ raw, RawTermDenotes (termCell ck.en.t.scope) ty raw →
        ∃ raw', RawTermDenotes (termCell ck.en.t.scope) e raw' ∧
          Unannotates g.unary.val g.binary.val raw raw' := by
  obtain ⟨g, rfl, hsome, hnone, hun⟩ := unannotated_ok hwn h
  exact ⟨g, rfl, hsome, gadgets_after hwn hrows hg hsome hnone, hun⟩


end Layered.Check

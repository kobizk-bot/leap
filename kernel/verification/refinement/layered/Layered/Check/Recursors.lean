import Layered.Check.Ctors

/-!
# Recursor Declarations (`inductive.rs`: `recursor_declarations`)

The recursors of a block are built in a fresh local context: the block's parameters are opened as
checker locals by `binder_locals`, then the motives, the minor premises and the declarations follow.
Each phase keeps the checker invariant and opens handles that are checker locals with increasing
indices.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- `Checker::pi` (`check.rs`): an accepted call reduces `e` to a Π node `w`, which is `e` or a certified
reduct of it. -/
theorem checker_pi_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w a b : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.pi ck e = Result.ok (.Ok (w, a, b), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      termCell ck'.en.t.scope w.val = some (.Pi a b) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      (∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w) ∧
      (∀ F, (∀ i, F i → i < ck.en.locals.val.length) → LocalsScoped ck.en.t.scope ck.en.locals.val F →
        RawScoped ck.en.t.scope e F → RawScoped ck'.en.t.scope w F) ∧
      ck'.en.locals = ck.en.locals := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w0 =>
    obtain ⟨G1, hq, hck, hlt, hc, hcl, -, hloc⟩ := checker_whnf_ok hinv ho he hw
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    peel h as ⟨n, hn⟩
    cases n with
    | Pi a0 b0 =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨raw, hraw⟩ := hq.outer.store.terms.decodes _ hlt
      obtain ⟨node, hcell⟩ := rawTermDenotes_cell hraw
      exact ⟨G1, hq, hck, (view_node_cell hq.outer.store.terms.store.packed hq.outer.store.terms.store.extra hn hcell) ▸ hcell, hc, hcl, fun F nativeAuthorizedFrame hL hR => hq.scoped hcl hlt nativeAuthorizedFrame hL hR, hloc⟩
    | _ =>
      unwind h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- `Checker::is_whnf` accepts a Π node. -/
theorem is_whnf_pi {ck : check.Checker} {e a b : U32}
    (hpwf : ArenaWF ck.en.t.scope.packed)
    (hc : termCell ck.en.t.scope e.val = some (.Pi a b)) : check.Checker.is_whnf ck e = Result.ok true := by
  obtain ⟨p, hp⟩ := termCell_packed hc
  have hidx := hpwf.packed_uncached_of_arenaCell (i := UScalar.cast .Usize e) (by rwa [cast_usize_val])
  have hview : scope_backend.Storage.view_node ck.en.t.scope e = Result.ok (.Pi a b) := by
    rw [termCell_eq, hp, Option.bind_some] at hc
    unfold packedTerm at hc
    unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
      scope_backend.PackedNode.decode_view
    simp only [lift, bind_ok, hidx]
    cases hk : p.kind <;> simp only [hk] at hc ⊢
    case Pi => cases hc; rfl
    all_goals simp [Option.bind_eq_some_iff] at hc
  simp only [check.Checker.is_whnf, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok, hview]

/-- `Checker::whnf` returns a literal Π and its input checker unchanged. -/
theorem checker_whnf_pi {ck ck' : check.Checker} {e w a b : U32}
    (hpwf : ArenaWF ck.en.t.scope.packed)
    (hc : termCell ck.en.t.scope e.val = some (.Pi a b))
    (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) : w = e ∧ ck' = ck := by
  simp only [check.Checker.whnf, check.Checker.reduce, is_whnf_pi hpwf hc, bind_ok, ↓reduceIte,
    check.Checker.certify, Aeneas.Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `Checker::pi` inspects a literal Π without changing the node or checker. -/
theorem checker_pi_literal {ck ck' : check.Checker} {e w a b a' b' : U32}
    (hpwf : ArenaWF ck.en.t.scope.packed)
    (hc : termCell ck.en.t.scope e.val = some (.Pi a' b'))
    (h : check.Checker.pi ck e = Result.ok (.Ok (w, a, b), ck')) : w = e ∧ ck' = ck := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r, ck1⟩, hwh, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨he, heq⟩ := checker_whnf_pi hpwf hc hwh
    rw [← he]
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    peel h as ⟨n, hn⟩
    cases n with
    | Pi a0 b0 =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      exact ⟨h'.1.1.symm, h'.2.symm.trans heq⟩
    | _ =>
      unwind h
      cases (Prod.mk.inj (Result.ok_injective h)).1

/-- A Π peel step reduces `e` to the Π node `w`: `e` itself when it is a Π node, otherwise a certified
reduct. -/
def PiStep (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) (e w : U32) : Prop :=
  w = e ∨ (WhnfCert W T Δ e w ∧ (∃ n, nodes e.val = some n ∧ ∀ a b, n ≠ .Pi a b) ∧
    ∀ V U S F, WorldExtends W V → LocalTable.Grows T U →
      CleanWorld V U Δ.context S F → CleanTerm V S F e → CleanTerm V S F w)

theorem PiStep.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : scope_backend.Storage}
    {e w : U32} (h : PiStep W T Δ (termCell a) e w) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend a b) : PiStep W' T' Δ (termCell b) e w := by
  exact h.imp id fun h => ⟨h.1.mono hX hg, h.2.1.imp fun _ hn' => ⟨hn.cells _ _ hn'.1, hn'.2⟩,
    fun V U S F hXV hTU hCW hCe => h.2.2 V U S F (hX.trans hXV) (fun c i l h => hTU c i l (hg c i l h)) hCW hCe⟩

/-- A checker step reducing `e` to `w` (leaving a Π node unchanged) and preserving cleanliness (`CleanTerm`) under any clean world/local extension is a `PiStep` once `e`'s node is known. -/
theorem PiStep.of_cert {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node} {e w : U32}
    (hcell : ∃ n, nodes e.val = some n) (hwc : w = e ∨ WhnfCert W T Δ e w)
    (hcl : ∀ V U S F, WorldExtends W V → LocalTable.Grows T U →
      CleanWorld V U Δ.context S F → CleanTerm V S F e → CleanTerm V S F w)
    (hlit : ∀ a b, nodes e.val = some (.Pi a b) → w = e) : PiStep W T Δ nodes e w := by
  obtain ⟨n, hn⟩ := hcell
  by_cases hP : ∃ a b, n = .Pi a b
  · obtain ⟨a, b, rfl⟩ := hP
    exact .inl (hlit a b hn)
  · exact hwc.imp id fun hc => ⟨hc, ⟨n, hn, fun a b h => hP ⟨a, b, h⟩⟩, hcl⟩

/-- Local numbers along the literal product prefix, up to the first step requiring reduction. -/
def LiteralBinderIds : RawTerm → Nat → List (U32 × RawTerm) → Prop
  | .pi _ body, k, q :: qs =>
      q.1.val = k ∧ LiteralBinderIds (body.substOne (.free q.1) 0) (k + 1) qs
  | _, _, _ => True

/-- How a walk peels Π binders, opening a local for each: each step reduces the current term to a Π
node (`PiStep`), opens the local `q` at the domain stripped of the annotations of the gadgets `gs` the checker
holds, and instantiates the body at it. -/
inductive PiPeel (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node)
    (gs : Option inductive.Gadgets) : U32 → List (U32 × RawTerm) → U32 → Prop
  | nil {e : U32} : PiPeel W T Δ nodes gs e ([] : List _) e
  | cons {e w a b e1 e' : U32} {ra rb : RawTerm} {q : U32 × RawTerm} {ps : List (U32 × RawTerm)} :
      PiStep W T Δ nodes e w → nodes w.val = some (.Pi a b) → RawTermDenotes nodes a ra →
      (∃ g, gs = some g ∧ Unannotates g.unary.val g.binary.val ra q.2) → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e1 (rb.substOne (.free q.1) 0) → PiPeel W T Δ nodes gs e1 ps e' →
      PiPeel W T Δ nodes gs e (q :: ps) e'

theorem PiPeel.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : scope_backend.Storage}
    {gs gs' : Option inductive.Gadgets} {e e' : U32} {ps : List (U32 × RawTerm)}
    (h : PiPeel W T Δ (termCell a) gs e ps e')
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') (hn : TermArenasExtend a b)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    PiPeel W' T' Δ (termCell b) gs' e ps e' := by
  induction h with
  | nil => exact .nil
  | cons hw hc hra hun hrb he1 _ ih =>
    obtain ⟨g, hg0, hU⟩ := hun
    exact .cons (hw.mono hX hg hn) (hn.cells _ _ hc) (hra.mono hn.cells) ⟨g, hgs g hg0, hU⟩ (hrb.mono hn.cells) (he1.mono hn.cells) ih

/-- How a walk instantiates Π binders at given locals: each step reduces the current term to a Π node
(`PiStep`) and instantiates the body at the local `q`. -/
inductive InstPis (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) :
    U32 → List (U32 × RawTerm) → U32 → Prop
  | nil {e : U32} : InstPis W T Δ nodes e ([] : List _) e
  | cons {e w a b e1 e' : U32} {rb : RawTerm} {q : U32 × RawTerm} {ps : List (U32 × RawTerm)} :
      PiStep W T Δ nodes e w → nodes w.val = some (.Pi a b) → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e1 (rb.substOne (.free q.1) 0) → InstPis W T Δ nodes e1 ps e' →
      InstPis W T Δ nodes e (q :: ps) e'

theorem InstPis.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {a b : scope_backend.Storage}
    {e e' : U32} {ps : List (U32 × RawTerm)} (h : InstPis W T Δ (termCell a) e ps e')
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') (hn : TermArenasExtend a b) :
    InstPis W' T' Δ (termCell b) e ps e' := by
  induction h with
  | nil => exact .nil
  | cons hw hc hrb he1 _ ih =>
    exact .cons (hw.mono hX hg hn) (hn.cells _ _ hc) (hrb.mono hn.cells) (he1.mono hn.cells) ih


/-- Every local appended to the checker during a step is value-free (`val = none`) and has a
full-checking inference replay in the final engine world and ghost local table. -/
def NewLocalsReplayed (en en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) : Prop :=
  ∀ i ty val, en.locals.val.length ≤ i → en'.locals.val[i]? = some (ty, val) →
    val = none ∧ ∃ τ, Replays (engineWorld en') G'.locals Δ (.infer .full CEnv.empty ty τ)

/-- A step that leaves `locals` unchanged vacuously satisfies `NewLocalsReplayed`. -/
theorem NewLocalsReplayed.of_same_locals {en en' : nbe.Engine} {G' : Ghost} {Δ : Ctx}
    (h : en'.locals = en.locals) : NewLocalsReplayed en en' G' Δ := by
  intro i ty val hi hget
  rw [h] at hget
  exact absurd (List.getElem?_eq_some_iff.mp hget).1 (Nat.not_lt_of_ge hi)

/-- Composition of `NewLocalsReplayed` along a `QuotePost` step. -/
theorem NewLocalsReplayed.trans {G1 G2 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine}
    (hq2 : QuotePost rows G1 Δ en1 en2 G2)
    (h1 : NewLocalsReplayed en en1 G1 Δ) (h2 : NewLocalsReplayed en1 en2 G2 Δ) :
    NewLocalsReplayed en en2 G2 Δ := by
  intro i ty val hi hget
  by_cases hlt : i < en1.locals.val.length
  · obtain ⟨ad, had⟩ := hq2.locals
    rw [had, List.getElem?_append_left hlt] at hget
    obtain ⟨hval, τ, hR⟩ := h1 i ty val hi hget
    exact ⟨hval, τ, hR.mono hq2.wx hq2.ghost.locals⟩
  · exact h2 i ty val (Nat.le_of_not_lt hlt) hget

/-- Appending a single value-free local `(ty, none)` with a full inference replay satisfies
`NewLocalsReplayed`. -/
theorem NewLocalsReplayed.of_push {en en' : nbe.Engine} {G' : Ghost} {Δ : Ctx} {ty : U32}
    (hloc : en'.locals.val = en.locals.val ++ [(ty, none)])
    (hR : ∃ τ, Replays (engineWorld en') G'.locals Δ (.infer .full CEnv.empty ty τ)) :
    NewLocalsReplayed en en' G' Δ := by
  intro i ty' val hi hget
  rw [hloc] at hget
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  simp only [List.length_append, List.length_singleton] at hlt
  have heq : i = en.locals.val.length := by omega
  subst heq
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  exact ⟨rfl, hR⟩

private theorem NewLocalsReplayed.step_push_same {G1 G2 G' : Ghost} {Δ : Ctx}
    {en0 en1 en2 en3 en' : nbe.Engine} {ty : U32}
    (hloc1 : en1.locals = en0.locals)
    (hq2 : QuotePost rows G1 Δ en1 en2 G2)
    (hloc2 : en2.locals.val = en1.locals.val ++ [(ty, none)])
    (hrep2 : ∃ τ, Replays (engineWorld en2) G2.locals Δ (.infer .full CEnv.empty ty τ))
    (hq3 : QuotePost rows G2 Δ en2 en3 G2) (hloc3 : en3.locals = en2.locals)
    (hqR : QuotePost rows G2 Δ en3 en' G') (hrepR : NewLocalsReplayed en3 en' G' Δ) :
    NewLocalsReplayed en0 en' G' Δ :=
  (((NewLocalsReplayed.of_same_locals hloc1).trans hq2 (.of_push hloc2 hrep2)).trans hq3
    (.of_same_locals hloc3)).trans hqR hrepR

/-- `inductive::binder_locals` loop (`inductive.rs:1461-1469`): an accepted walk opens one checked
local per peeled Π binder, at the binder's domain stripped of gadget annotations, and instantiates the
body at it. The new handles increase strictly and are consecutive along the literal Π prefix. -/
theorem binder_locals_loop_ok :
    ∀ (iter : core.ops.range.Range Usize) (c : check.Checker) (ty : U32) (locals : alloc.vec.Vec U32)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.binder_locals_loop iter c ty locals = Result.ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → ty.val < termLen c.en.t.scope → GadgetsInv c.en.t rows c.gadgets →
      ∀ qs, OpenedRun c.en.t.scope c.en.locals locals.val qs →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep c ck' ∧
        OpenedRun ck'.en.t.scope ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', c.en.locals.val.length ≤ q.1.val) ∧
        (∃ e', PiPeel (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ck'.gadgets ty qs' e' ∧
          ∀ F, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope c.en.locals.val F →
            RawScoped c.en.t.scope ty F → TeleScoped F qs' ∧
              RawScoped ck'.en.t.scope e' (addQs F qs') ∧
              LocalsScoped ck'.en.t.scope ck'.en.locals.val (addQs F qs')) ∧
        qs'.length = iter.«end».val - iter.start.val ∧
        (∀ r, RawTermDenotes (termCell c.en.t.scope) ty r → LiteralBinderIds r c.en.locals.val.length qs') ∧
        NewLocalsReplayed c.en ck'.en G' Δ := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter c ty locals out h vs ck' hout G Δ hinv ho hty hgI qs hopen
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hrange := range_next_cases hnext
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rcases hrange with ⟨hge, -, -⟩ | ⟨-, hso, -⟩
    · exact ⟨G, [], QuotePost.refl hinv ho, hgI, .inl rfl, by simpa using hopen,
        fun _ hq => (by cases hq),
        ⟨ty, .nil, fun F _ hL hR => ⟨trivial, by rw [addQs_nil]; exact hR, by rw [addQs_nil]; exact hL⟩⟩,
        (by simp; omega), (fun r _ => by cases r <;> trivial), .of_same_locals rfl⟩
    · cases hso
  | some _ =>
    obtain ⟨hlt, hs1, he1⟩ : iter.start.val < iter.«end».val ∧ iter1.start.val = iter.start.val + 1 ∧
        iter1.«end» = iter.«end» := by
      rcases hrange with ⟨-, hso, -⟩ | ⟨hlt, -, hs1, he1⟩
      · cases hso
      · exact ⟨hlt, hs1, he1⟩
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, hck, hcell, hwc, hcl1, hsc1, hloc1⟩ := checker_pi_ok hinv ho hty hpi
      have hstep : PiStep (engineWorld ck.en) G1.locals Δ (termCell c.en.t.scope) ty binder :=
        PiStep.of_cert (ho.cell hty) hwc hcl1
          fun _ _ hc => (checker_pi_literal ho.store.terms.store.packed hc hpi).1
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (termCell_some_lt hq1.outer.store.terms.store.packed hcell)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hgI1 : GadgetsInv ck.en.t rows ck.gadgets := hgI.of_eq (by rw [hck]) hq1.xN hq1.xL
      obtain ⟨g, rfl, hsome, hnone, hunr⟩ := unannotated_ok hq1.outer.store.terms.store hun
      have hgg : GadgetsInv ck.en.t rows (some g) :=
        gadgets_after hq1.outer.store.terms.store hq1.outer.env.table hgI1 hsome hnone
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hrep2⟩ :=
          checked_local_ok (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        have hg2' : ck2.gadgets = some g := hg2
        obtain ⟨locals1, hpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hq3, hr3⟩ := subst_post hq2'.inv hq2'.outer (by rw [hloc2']; simp)
          (hrb.mono hx2.cells) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2.cells⟩
        have hcl0 : c.en.locals.val.length ≤ ck.en.locals.val.length := by
          rw [hloc1]
        have hrun1 : OpenedRun t.scope ck2.en.locals locals1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN
            ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
          exact hxlen'.symm ▸ hloc1.symm ▸ hv.lt_len
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        have hq23 := hq2'.trans hq3
        obtain ⟨G', qs', hqR, hgR, hstabR, hrunR, hfresh, ⟨e', hpeel, hscR⟩, hlenR, litR, hrepR⟩ :=
          ih _ _ _ _ _ h vs ck' rfl G2 Δ hq3.inv hq3.outer (termCell_some_lt hq3.outer.store.terms.store.packed hn1)
            (hgg.of_eq hg2' hq23.xN hq23.xL) _ hrun1
        have hqK := hq23.trans hqR
        have hgK : ck'.gadgets = some g := hstabR.keep hg2'
        have hstepC : GadgetsStep c ck' :=
          GadgetsStep.trans (.inl (by rw [hck]))
            (GadgetsStep.trans
              (GadgetsStep.of_call (c := ck) (d := { ck2 with en := { ck2.en with t := t } })
                hsome hnone hg2' hq1.outer.store.terms.store hq3.outer.store.terms.store hq23.xN hq23.xL hq23.env hq23.context)
              hstabR hq3.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context)
            hq1.outer.store.terms.store hqR.outer.store.terms.store hqK.xN hqK.xL hqK.env hqK.context
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, hgR, hstepC,
          (by rw [List.append_assoc] at hrunR; exact hrunR),
          fun q hq => ?_,
          ⟨e', .cons (hstep.mono hqK.wx hqK.ghost.locals (hq1.xN.trans hqK.xN)) (hqK.xN.cells _ _ hcell)
            (hra.mono hqK.xN.cells) ⟨g, hgK, hUn⟩ (hrb.mono hqK.xN.cells) (hr3.mono hqR.xN.cells) hpeel, fun F nativeAuthorizedFrame hL hR => ?_⟩, ?_, ?_,
          NewLocalsReplayed.step_push_same hloc1 hq2' hloc2' hrep2 hq3 rfl hqR hrepR⟩
        rotate_left 1
        · -- the opened domain mentions the allowed locals, the instantiated body also the new local
          have hpi := (hsc1 F nativeAuthorizedFrame hL hR).of_raw hrbd
          have hra1F : ∀ i, FreeIn i ra1 → F i.val := fun i hi => hpi i (.inl (freeIn_unannotates hUn hi))
          have hFx : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (nativeAuthorizedFrame i hi) hcl0
          have hF2 : ∀ i, (F i ∨ i = x.val) → i < ck2.en.locals.val.length := fun i hi => by
            rw [hloc2', List.length_append, List.length_singleton]
            rcases hi with hi | rfl
            · exact Nat.lt_succ_of_lt (hFx i hi)
            · rw [hxlen']; exact Nat.lt_succ_self _
          have hL2 : LocalsScoped ck2.en.t.scope ck2.en.locals.val (fun i => F i ∨ i = x.val) := by
            have hpush := (hL.grow hq1.xN hq1.locals nativeAuthorizedFrame).push hFx ⟨ra1, hra1, hra1F⟩
            rw [← hxlen', ← hloc2'] at hpush
            exact hpush.grow hx2 ⟨[], by simp⟩ (fun i hi => hF2 i hi)
          have hR3 : RawScoped t.scope ty1 (fun i => F i ∨ i = x.val) := ⟨_, hr3, fun i hi => by
            rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
            · exact .inl (hpi i (.inr h))
            · rw [List.mem_singleton] at ha; subst ha; exact .inr (by simp only [FreeIn] at h; rw [h])⟩
          obtain ⟨hT, hRe, hLe⟩ := hscR _ hF2 (hL2.grow hq3.xN hq3.locals hF2) hR3
          refine ⟨⟨hra1F, hT⟩, hRe.mono (TermArenasExtend.refl _) fun i hi => addQs_cons hi, ?_⟩
          rw [← addQs_cons_eq]
          exact hLe
        · rw [List.length_cons, hlenR, hs1, he1]
          exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hlt)
        · intro r hr
          cases r <;> try trivial
          cases hr with
          | pi node hA hB =>
            obtain ⟨he, heq⟩ := checker_pi_literal ho.store.terms.store.packed node hpi
            subst binder ck
            cases Option.some.inj (hcell.symm.trans node)
            cases hrb.functional hB
            refine ⟨hxlen', ?_⟩
            have rest := litR _ hr3
            simpa only [hloc2', List.length_append, List.length_singleton] using rest
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_of_eq (hloc1 ▸ hxlen'.symm)
        · exact Nat.le_trans (by rw [← hloc1, hloc2', List.length_append]; exact Nat.le_add_right _ _) (hfresh q hq)
/-! ### Term writes as checker steps -/

/-- A write that replaces only the engine's term scope, as a checker step. -/
theorem scope_write_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hsc : ScopeOnly en.t t') (hok' : StoreOK t'.u.levels t'.scope)
    (hx : TermArenasExtend en.t.scope t'.scope) :
    QuotePost rows G Δ en { en with t := t' } G := by
  have hu : t'.u = en.t.u := ScopeOnly.u hsc
  have hl : ArenaExtends en.t.u.levels t'.u.levels := by rw [hu]; exact .refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step ho
    (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok'
    (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx hl
  exact QuotePost.of_terms hinv' ho' hx hl hX

theorem apps_nil {t t' : term.Terms} {f i : U32} {args : Slice U32} (hargs : args.val = [])
    (h : term.Terms.apps t f args = Result.ok (i, t')) : t' = t ∧ i = f := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  unfold term.Terms.apps_loop at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, -⟩ := slice_next_rest hnext
  simp only [sliceRest, List.drop_zero, hargs, List.head?_nil] at ho
  subst ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-- `Terms::apps` on the engine's terms as a checker step: applying to arguments needs the checker's
locals only when there are arguments. -/
theorem apps_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f i : U32} {args : Slice U32} {t' : term.Terms}
    {rf : RawTerm} {ras : List RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (_hloc : args.val ≠ [] → en.locals.val ≠ [])
    (hf : RawTermDenotes (termCell en.t.scope) f rf)
    (hargs : List.Forall₂ (RawTermDenotes (termCell en.t.scope)) args.val ras)
    (h : term.Terms.apps en.t f args = Result.ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (termCell t'.scope) i (ras.foldl .app rf) := by
  obtain ⟨hok', hx, -, hr⟩ := apps_store_ok ho.store hf hargs h
  exact ⟨scope_write_post hinv ho (apps_scope h) hok' hx, hr⟩

/-- `Terms::constant` on the engine's terms as a checker step. -/
theorem constant_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n i : U32} {us : Slice U32} {t' : term.Terms}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (h : term.Terms.constant en.t n us = Result.ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (termCell t'.scope) i (.const n us.val) := by
  unfold term.Terms.constant at h
  obtain ⟨ua, hua, h⟩ := bind_eq_ok h
  obtain ⟨hinv', ho', hX, hxN, hxL, hr⟩ :=
    hinv.node_step ho (n := .Const n ua) (r := .const n (UniverseArgs.toList ua)) rfl h
  rw [universe_args_toList hua] at hr
  exact ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, hr⟩


/-! ### Instantiating parameters and opening indices -/

/-- `inductive::instantiate_pis` loop (`inductive.rs`): an accepted walk reduces to a Π node and
instantiates its body at the next parameter handle, a checker local. -/
theorem instantiate_pis_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (c : check.Checker) (ty : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.instantiate_pis_loop iter c ty = Result.ok out →
      ∀ ty' ck', out = (.Ok ty', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → ty.val < termLen c.en.t.scope →
      ∀ ps, List.Forall₂ (VarOK c.en.t.scope c.en.locals) (sliceRest iter) ps →
      ∃ G', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.gadgets = c.gadgets ∧
        ty'.val < termLen ck'.en.t.scope ∧
        InstPis (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ty ps ty' ∧
        (∀ F, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope c.en.locals.val F →
          RawScoped c.en.t.scope ty F → (∀ q ∈ ps, F q.1.val) → RawScoped ck'.en.t.scope ty' F) ∧
        ck'.en.locals = c.en.locals := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter c ty out h ty' ck' hout G Δ hinv ho hty ps hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil] at hps
    cases hps
    exact ⟨G, QuotePost.refl hinv ho, rfl, hty, .nil, fun _ _ _ hR _ => hR, rfl⟩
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
      obtain ⟨G1, hq1, hck, hcell, hwc, hcl1, hsc1, hloc1⟩ := checker_pi_ok hinv ho hty hpi
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (termCell_some_lt hq1.outer.store.terms.store.packed hcell)
      obtain ⟨ra, rb, rfl, -, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hvq := hq.grow hq1.xN hq1.locals
      have hlt := hvq.lt_len
      obtain ⟨_, _, hcp, _, _⟩ := hvq
      obtain ⟨hq2, hr2⟩ := subst_post hq1.inv hq1.outer
        (fun hnil => by rw [hnil] at hlt; simp at hlt) hrb (.free hcp) hsub
      obtain ⟨n2, hn2⟩ := rtd_cell hr2
      obtain ⟨G', hqR, hgR, htyR, hinst, hscR, hlocR⟩ := ih _ _ _ _ h ty' ck' rfl G1 Δ hq2.inv hq2.outer
        (termCell_some_lt hq2.outer.store.terms.store.packed hn2) ps'
        (hps'.imp (fun _ _ hv => hv.grow ((hq1.trans hq2).xN) (hq1.trans hq2).locals))
      have hqK := hq2.trans hqR
      have hq12 := hq1.trans hq2
      have hstep : PiStep (engineWorld ck.en) G1.locals Δ (termCell c.en.t.scope) ty binder :=
        PiStep.of_cert (ho.cell hty) hwc hcl1
          fun _ _ hc => (checker_pi_literal ho.store.terms.store.packed hc hpi).1
      refine ⟨G', hq12.trans hqR, by rw [hgR]; change ck.gadgets = c.gadgets; rw [hck], htyR,
        .cons (hstep.mono hqK.wx hqK.ghost.locals (hq1.xN.trans hqK.xN)) (hqK.xN.cells _ _ hcell) (hrb.mono hqK.xN.cells)
          (hr2.mono hqR.xN.cells) hinst, fun F nativeAuthorizedFrame hL hR hps => ?_, hlocR.trans hloc1⟩
      -- the instantiated body mentions the allowed locals and the parameter
      have hpi := (hsc1 F nativeAuthorizedFrame hL hR).of_raw hrbd
      refine hscR F (fun i hi => lt_of_lt_of_le (nativeAuthorizedFrame i hi) hq12.locals_le) (hL.grow hq12.xN hq12.locals nativeAuthorizedFrame)
        ⟨_, hr2, fun i hi => ?_⟩
        (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
      · exact hpi i (.inr h)
      · simp only [List.mem_singleton] at ha
        subst ha
        simp only [FreeIn] at h
        rw [← h]
        exact hps _ List.mem_cons_self

/-- `inductive::index_locals` loop (`inductive.rs`): an accepted walk opens one checked local per Π
binder of the reduct, fresh and in order, and stops at a reduct that is not a Π node. -/
theorem index_locals_loop_ok :
    ∀ (c : check.Checker) (ty : U32) (indices : alloc.vec.Vec U32) (e : env.Environment)
      (c1 : synthetic.Context)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.index_locals_loop c ty indices e c1 = Result.ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → ty.val < termLen c.en.t.scope → GadgetsInv c.en.t rows c.gadgets →
      ∀ qs, OpenedRun c.en.t.scope c.en.locals indices.val qs →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep c ck' ∧
        OpenedRun ck'.en.t.scope ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', c.en.locals.val.length ≤ q.1.val) ∧
        (∀ F, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope c.en.locals.val F →
          RawScoped c.en.t.scope ty F → TeleScoped F qs' ∧
            LocalsScoped ck'.en.t.scope ck'.en.locals.val (addQs F qs')) ∧
        (∃ eF, PiPeel (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ck'.gadgets ty qs' eF ∧
          ∃ wF nF, (wF = eF ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ eF wF) ∧
            termCell ck'.en.t.scope wF.val = some nF ∧ ∀ a b, nF ≠ .Pi a b) ∧
        NewLocalsReplayed c.en ck'.en G' Δ := by
  partial_induct inductive.index_locals_loop
  intro loop ih c ty indices e c1 out h vs ck' hout G Δ hinv ho hty hgI qs hopen
  subst hout
  obtain ⟨⟨r, ck⟩, hw, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective hs
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w =>
    obtain ⟨G1, hq1, hck, hwlt, hwc, hclw, -, hloc1⟩ := checker_whnf_ok hinv ho hty hw
    have hgI1 : GadgetsInv ck.en.t rows ck.gadgets := hgI.of_eq (by rw [hck]) hq1.xN hq1.xL
    have hsc1 := fun F hF hL hR => hq1.scoped (e := ty) hclw hwlt (F := F) hF hL hR
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hs
    obtain ⟨nv, hview, hs⟩ := bind_eq_ok hs
    obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes hwlt
    obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrbd
    have hnv := view_node_cell hq1.outer.store.terms.store.packed hq1.outer.store.terms.store.extra hview hcell
    cases nv with
    | Pi a b =>
      subst n
      have hstep : PiStep (engineWorld ck.en) G1.locals Δ (termCell c.en.t.scope) ty w :=
        PiStep.of_cert (ho.cell hty) hwc hclw
          fun _ _ hc => (checker_whnf_pi ho.store.terms.store.packed hc hw).1
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      obtain ⟨g, rfl, hsome, hnone, hunr⟩ := unannotated_ok hq1.outer.store.terms.store hun
      have hgg : GadgetsInv ck.en.t rows (some g) :=
        gadgets_after hq1.outer.store.terms.store hq1.outer.env.table hgI1 hsome hnone
      obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hrep2⟩ :=
          checked_local_ok (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hg2' : ck2.gadgets = some g := hg2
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
        have hcl0 : c.en.locals.val.length ≤ ck.en.locals.val.length := by
          rw [hloc1]
        have hrun1 : OpenedRun t.scope ck2.en.locals indices1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN
            ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
          have := hv.lt_len
          rw [hxlen']
          omega
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        have hq23 := hq2'.trans hq3
        obtain ⟨G', qs', hqR, hgR, hstabR, hrunR, hfresh, hscR, ⟨eF, hpeel, hfin⟩, hrepR⟩ :=
          ih _ _ _ _ _ _ h vs ck' rfl G2 Δ hq3.inv hq3.outer
            (termCell_some_lt hq3.outer.store.terms.store.packed hn1) (hgg.of_eq hg2' hq23.xN hq23.xL) _ hrun1
        have hqK := hq23.trans hqR
        have hgK : ck'.gadgets = some g := hstabR.keep hg2'
        have hstepC : GadgetsStep c ck' :=
          GadgetsStep.trans (.inl (by rw [hck]))
            (GadgetsStep.trans
              (GadgetsStep.of_call (c := ck) (d := { ck2 with en := { ck2.en with t := t } })
                hsome hnone hg2' hq1.outer.store.terms.store hq3.outer.store.terms.store hq23.xN hq23.xL hq23.env hq23.context)
              hstabR hq3.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context)
            hq1.outer.store.terms.store hqR.outer.store.terms.store hqK.xN hqK.xL hqK.env hqK.context
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, hgR, hstepC,
          (by rw [List.append_assoc] at hrunR; exact hrunR),
          fun q hq => ?_, fun F hF hL hR => ?_, ⟨eF,
          .cons (hstep.mono hqK.wx hqK.ghost.locals (hq1.xN.trans hqK.xN)) (hqK.xN.cells _ _ hcell) (hra.mono hqK.xN.cells)
            ⟨g, hgK, hUn⟩ (hrb.mono hqK.xN.cells) (hr3.mono hqR.xN.cells) hpeel, hfin⟩,
          NewLocalsReplayed.step_push_same hloc1 hq2' hloc2' hrep2 hq3 rfl hqR hrepR⟩
        rotate_left
        · -- the opened index mentions the allowed locals, the instantiated body also the new local
          have hpi := (hsc1 F hF hL hR).of_raw hrbd
          have hra1F : ∀ i, FreeIn i ra1 → F i.val := fun i hi => hpi i (.inl (freeIn_unannotates hUn hi))
          have hFx : ∀ i, F i → i < ck.en.locals.val.length := fun i hi => lt_of_lt_of_le (hF i hi) hcl0
          have hF2 : ∀ i, (F i ∨ i = x.val) → i < ck2.en.locals.val.length := fun i hi => by
            rw [hloc2', List.length_append, List.length_singleton]
            rcases hi with hi | rfl
            · exact Nat.lt_succ_of_lt (hFx i hi)
            · rw [hxlen']; exact Nat.lt_succ_self _
          have hL2 : LocalsScoped ck2.en.t.scope ck2.en.locals.val (fun i => F i ∨ i = x.val) := by
            have hpush := (hL.grow hq1.xN hq1.locals hF).push hFx ⟨ra1, hra1, hra1F⟩
            rw [← hxlen', ← hloc2'] at hpush
            exact hpush.grow hx2 ⟨[], by simp⟩ (fun i hi => hF2 i hi)
          have hR3 : RawScoped t.scope ty1 (fun i => F i ∨ i = x.val) := ⟨_, hr3, fun i hi => by
            rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
            · exact .inl (hpi i (.inr h))
            · rw [List.mem_singleton] at ha; subst ha; exact .inr (by simp only [FreeIn] at h; rw [h])⟩
          obtain ⟨hT, hLe⟩ := hscR _ hF2 (hL2.grow hq3.xN hq3.locals hF2) hR3
          refine ⟨⟨hra1F, hT⟩, ?_⟩
          rw [← addQs_cons_eq]
          exact hLe
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_of_eq (by rw [← hloc1, hxlen'])
        · have hle : ck.en.locals.val.length ≤ ck2.en.locals.val.length := by
            rw [hloc2', List.length_append]; exact Nat.le_add_right _ _
          exact Nat.le_trans (by rw [← hloc1]; exact hle) (hfresh q hq)
    | _ =>
      cases Result.ok_injective hs
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨G1, [], hq1, hgI1, .inl (by rw [hck]),
        by simpa using hopen.grow hq1.xN hq1.locals, fun _ hq => (by cases hq),
        fun F hF hL _ => ⟨trivial, by rw [addQs_nil]; exact hL.grow hq1.xN hq1.locals hF⟩, ⟨ty, .nil,
        w, _, hwc, hcell, fun _ _ hc => by
          rw [hc] at hnv
          simp only [reduceCtorEq, and_false, false_and, exists_false] at hnv⟩, .of_same_locals hloc1⟩

/-! ### Motives -/

/-- The major premise's type: the family applied to the parameters and the indices. -/
def majorRaw (n : U32) (us : List U32) (pqs qsI : List (U32 × RawTerm)) : RawTerm :=
  (qsI.map fun q => RawTerm.free q.1).foldl .app ((pqs.map fun q => RawTerm.free q.1).foldl .app (.const n us))

/-- The motive's type: the Π over the indices and the major premise into the elimination sort. -/
def motiveRaw (qsI : List (U32 × RawTerm)) (xM : U32) (rM : RawTerm) (elim : U32) : RawTerm :=
  bindRaw false qsI (bindRaw false ([(xM, rM)]) (.sort elim))

/-- `inductive::motive_info` (`inductive.rs:1492-1517`): an accepted call opens, after the block's
parameters, the indices of a family as fresh locals, then its major premise at the family applied to
the parameters and indices, then the motive at the Π type of the major premise and indices into the
elimination sort. -/
theorem motive_info_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {i : inductive.Ind}
    {params levels : Slice U32} {elim : U32} {info : inductive.Info}
    (h : inductive.motive_info ck i params levels elim = Result.ok (.Ok info, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hty : i.d.ty.val < termLen ck.en.t.scope) {pqs : List (U32 × RawTerm)}
    (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    (hL : LocalsScoped ck.en.t.scope ck.en.locals.val (addQs (fun _ => False) pqs))
    (hcl : RawScoped ck.en.t.scope i.d.ty (fun _ => False)) (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ (G' : Ghost) (tyI eI : U32) (qsI : List (U32 × RawTerm)) (xM xMo : U32),
      QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      info.indices.val.length = i.indices.val ∧
      InstPis (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) i.d.ty pqs tyI ∧
      PiPeel (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ck'.gadgets tyI qsI eI ∧
      (∃ wF nF, (wF = eI ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ eI wF) ∧
        termCell ck'.en.t.scope wF.val = some nF ∧ ∀ a b, nF ≠ .Pi a b) ∧
      OpenedRun ck'.en.t.scope ck'.en.locals (info.indices.val ++ [info.major, info.motive])
        (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
          (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)]) ∧
      (∀ q ∈ qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
          (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)],
        ck.en.locals.val.length ≤ q.1.val) ∧
      TeleScoped (addQs (fun _ => False) pqs) qsI ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  have hPlt : ∀ j, addQs (fun _ => False) pqs j → j < ck.en.locals.val.length := fun j hj => by
    obtain ⟨q, hq, rfl⟩ := hj.resolve_left id
    obtain ⟨v, hv⟩ := forall₂_mem_right hps hq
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
  obtain ⟨G1, hq1, hg1, hval, hinst, hscP, hloc1⟩ := instantiate_pis_loop_ok _ _ _ _ hip _ _ rfl G Δ hinv ho hty pqs
    (by simp only [sliceRest, List.drop_zero]; exact hps)
  obtain ⟨⟨r1, ck2⟩, hil, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val1 =>
  unfold inductive.index_locals at hil
  obtain ⟨G2, qsI, hq2, hgI2, hstab2, hrunI, hfreshI, hscI, ⟨eI, hpeelI, hfinI⟩, hrep2⟩ :=
    index_locals_loop_ok _ _ _ _ _ _ hil _ _ rfl G1 Δ hq1.inv hq1.outer hval (hgI.of_eq hg1 hq1.xN hq1.xL) ([] : List _)
      ⟨.nil, .nil⟩
  simp only [List.nil_append] at hrunI
  have hTI : TeleScoped (addQs (fun _ => False) pqs) qsI :=
    (hscI _ (fun j hj => lt_of_lt_of_le (hPlt j hj) hq1.locals_le) (hL.grow hq1.xN hq1.locals hPlt)
      (hscP _ hPlt hL (hcl.mono (TermArenasExtend.refl _) fun _ h => h.elim)
        fun q hq => .inr ⟨q, hq, rfl⟩)).1
  simp only at h
  split at h
  · unwind h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  rename_i hidx
  have hlenI : val1.val.length = i.indices.val := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
    rw [← hidx]
    simp [alloc.vec.Vec.len]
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
  | Ok val2 =>
  have hq12 := hq1.trans hq2
  have hpsK : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals) params.val pqs :=
    hps.imp (fun _ _ hv => hv.grow hq12.xN hq12.locals)
  obtain ⟨hqC, hrC⟩ := constant_post hq2.inv hq2.outer hcf
  have hpsC : List.Forall₂ (VarOK t.scope ck2.en.locals) params.val pqs :=
    hpsK.imp (fun _ _ hv => hv.grow hqC.xN ⟨[], by simp⟩)
  have hnonP : params.val ≠ [] → ck2.en.locals.val ≠ [] := fun hne hnil => by
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hpsK (by rw [hp]; exact List.mem_cons_self)
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  obtain ⟨hqA1, hrA1⟩ := apps_post (en := { ck2.en with t := t }) hqC.inv hqC.outer
    hnonP hrC (varOK_args hpsC) hit
  have hrunI1 : OpenedRun t1.scope ck2.en.locals val1.val qsI :=
    hrunI.grow (hqC.xN.trans hqA1.xN) ⟨[], by simp⟩
  have hnonI : (alloc.vec.Vec.deref val1).val ≠ [] → ck2.en.locals.val ≠ [] := fun hne hnil => by
    have hne' : val1.val ≠ [] := by simpa [alloc.vec.Vec.deref] using hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne'
    obtain ⟨q, hq⟩ := forall₂_mem_left hrunI1.1 (by rw [hp]; exact List.mem_cons_self)
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  obtain ⟨hqA2, hrA2⟩ := apps_post (en := { ck2.en with t := t1 }) hqA1.inv hqA1.outer hnonI hrA1
    (ras := qsI.map fun q => RawTerm.free q.1)
    (by rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref]]; exact varOK_args hrunI1.1)
    hit1
  obtain ⟨xM, hxM, hlocM, -, hxM3, -, hcellM, -, -, -, hg3, G3, hq3, hrep3⟩ :=
    checked_local_ok (ck := { ck2 with en := { ck2.en with t := t2 } }) hqA2.inv hqA2.outer hcl3
  have hrM : RawTermDenotes (termCell t2.scope) it1 (majorRaw i.d.name levels.val pqs qsI) := hrA2
  have hq3' : QuotePost rows G2 Δ { ck2.en with t := t2 } ck3.en G3 := hq3
  have hlocM' : ck3.en.locals.val = ck2.en.locals.val ++ [(it1, none)] := hlocM
  have hxM' : xM.val = ck2.en.locals.val.length := hxM
  obtain ⟨⟨sort, t3⟩, hsort, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hiN, hoN, hXN, hxNN, hxLN, hrS⟩ :=
    hq3'.inv.node_step hq3'.outer (n := .«Sort» elim) (r := .sort elim) rfl hsort
  have hqN := QuotePost.of_terms hiN hoN hxNN hxLN hXN
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hs1v : s1.val = [val2] := by
    simp only [lift] at hs1
    cases Result.ok_injective hs1
    rfl
  obtain ⟨⟨mt, ck4⟩, hb1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hlocM_ne : ck3.en.locals.val ≠ [] := by rw [hlocM']; simp
  have hlocxM : ck3.en.locals.val[xM.val]? = some (it1, none) := by rw [hlocM', hxM']; simp
  obtain ⟨hqB1, hrB1⟩ := checker_bind_post (ck := { ck3 with en := { ck3.en with t := t3 } }) hqN.inv
    hqN.outer hlocM_ne
    (xs := [(xM, majorRaw i.d.name levels.val pqs qsI)]) (by
      rw [hs1v]
      exact .cons ⟨it1, none, hxNN.cells _ _ hcellM, hlocxM, (hrM.mono hxM3.cells).mono hxNN.cells⟩ .nil)
    (by rw [hs1v]; simp) hrS hb1
  obtain ⟨⟨mt1, ck5⟩, hb2, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hq3B := (hq3'.trans hqN).trans hqB1
  have hrunI4 : OpenedRun ck4.en.t.scope ck4.en.locals val1.val qsI :=
    hrunI1.grow ((hqA2.xN.trans hxM3).trans (hqN.xN.trans hqB1.xN)) (by
      obtain ⟨ad, had⟩ := hq3B.locals
      exact ⟨ad, had⟩)
  have hIlt : ∀ q ∈ qsI, q.1.val < xM.val := fun q hq => by
    obtain ⟨v, hv⟩ := forall₂_mem_right hrunI.1 hq
    rw [hxM']; exact hv.lt_len
  have hsmallI : (alloc.vec.Vec.deref val1).val.length < 2 ^ 32 := by
    rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref], hrunI.1.length_eq]
    have hpw : (qsI.map fun q : U32 × RawTerm => q.1.val).Pairwise (· < ·) := List.pairwise_map.mpr hrunI.2
    have hb := pairwise_lt_length_le hpw (fun n hn => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      exact hIlt q hq)
    simp only [List.length_map] at hb
    exact Nat.lt_of_le_of_lt hb xM.hBounds
  obtain ⟨hqB2, hrB2⟩ := checker_bind_post hqB1.inv hqB1.outer
    (by obtain ⟨ad, had⟩ := ((hqN.trans hqB1)).locals; rw [had]; simp [hlocM_ne])
    (by rw [show (alloc.vec.Vec.deref val1).val = val1.val by simp [alloc.vec.Vec.deref]]; exact hrunI4.1)
    hsmallI hrB1 hb2
  have hrMo : RawTermDenotes (termCell ck5.en.t.scope) mt1
      (motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim) := hrB2
  obtain ⟨⟨r3, ck6⟩, hcl6, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val3 =>
  obtain ⟨xMo, hxMo, hlocMo, -, hxMo6, -, hcellMo, -, -, -, hg6, G6, hq6, hrep6⟩ :=
    checked_local_ok (ck := ck5) hqB2.inv hqB2.outer hcl6
  have hgF : ck6.gadgets = ck2.gadgets := by
    obtain ⟨_, hck4, -⟩ := checker_bind_scope hb1
    obtain ⟨_, hck5, -⟩ := checker_bind_scope hb2
    rw [hg6, hck5, hck4]
    exact hg3
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hq06 := (((((((hq1.trans hq2).trans hqC).trans hqA1).trans hqA2).trans hq3B).trans hqB2).trans hq6)
  have hl35 : ck3.en.locals.val.length ≤ ck5.en.locals.val.length := by
    obtain ⟨ad, had⟩ := hqB1.trans hqB2 |>.locals
    have hlq := hqN.locals
    obtain ⟨ad0, had0⟩ := hlq
    rw [had, had0]; simp
  have hrunM : OpenedRun ck5.en.t.scope ck5.en.locals (val1.val ++ [val2]) (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI)]) :=
    (hrunI4.grow hqB2.xN hqB2.locals).push
      (⟨it1, none, (hxNN.trans (hqB1.xN.trans hqB2.xN)).cells _ _ hcellM, by
        obtain ⟨ad, had⟩ := (hqN.trans hqB1).trans hqB2 |>.locals
        rw [had, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlocxM).1]; exact hlocxM,
        (hrM.mono hxM3.cells).mono (hxNN.trans (hqB1.xN.trans hqB2.xN)).cells⟩) hIlt
  have hlocMo' : ck6.en.locals.val[xMo.val]? = some (mt1, none) := by rw [hlocMo, hxMo]; simp
  have hq26 := (((((hqC.trans hqA1).trans hqA2).trans hq3B).trans hqB2).trans hq6)
  have hq16 := hq2.trans hq26
  obtain ⟨wF, nF, hwF, hcF, hnF⟩ := hfinI
  have hloc35 : ck5.en.locals = ck3.en.locals := by
    obtain ⟨_, hck4, -⟩ := checker_bind_scope hb1
    obtain ⟨_, hck5, -⟩ := checker_bind_scope hb2
    rw [hck5, hck4]
  have hrep06 : NewLocalsReplayed ck.en ck6.en G6 Δ :=
    ((((((NewLocalsReplayed.of_same_locals hloc1).trans hq2 hrep2).trans ((hqC.trans hqA1).trans hqA2)
      (.of_same_locals rfl)).trans hq3' (.of_push hlocM' hrep3)).trans ((hqN.trans hqB1).trans hqB2)
      (.of_same_locals hloc35)).trans hq6 (.of_push hlocMo hrep6))
  have hstep06 : GadgetsStep ck ck6 :=
    GadgetsStep.trans (.inl hg1)
      (GadgetsStep.trans hstab2 (.inl hgF) hq2.outer.store.terms.store hq6.outer.store.terms.store hq26.xN hq26.xL hq26.env hq26.context)
      hq1.outer.store.terms.store hq6.outer.store.terms.store hq16.xN hq16.xL hq16.env hq16.context
  refine ⟨G6, val, eI, qsI, xM, xMo, hq06, hgI2.of_eq hgF hq26.xN hq26.xL,
    hstep06, by rw [← hlenI],
    hinst.mono hq16.wx hq16.ghost.locals hq16.xN,
    hpeelI.mono hq26.wx hq26.ghost.locals hq26.xN (fun g hg => by rw [hgF]; exact hg),
    ⟨wF, nF, hwF.imp id (·.mono hq26.wx hq26.ghost.locals), hq26.xN.cells _ _ hcF, hnF⟩, ?_, ?_, hTI, hrep06⟩
  · have hrun6 := (hrunM.grow hxMo6 ⟨[(mt1, none)], hlocMo⟩).push (v := val3) (q := (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim))
      ⟨mt1, none, hcellMo, hlocMo', hrMo.mono hxMo6.cells⟩ (fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · have := hIlt p hp
          rw [hxMo]
          rw [hlocM'] at hl35
          simp at hl35
          omega
        · simp only [List.mem_singleton] at hp
          subst hp
          change xM.val < xMo.val
          rw [hxMo, hxM']
          rw [hlocM'] at hl35
          simp at hl35
          omega)
    simpa using hrun6
  · intro q hq
    have hcl1 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
      obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
    have hcl2 : ck1.en.locals.val.length ≤ ck2.en.locals.val.length := by
      obtain ⟨ad, had⟩ := hq2.locals; rw [had]; simp
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with hq | rfl | rfl
    · have := hfreshI q hq; omega
    · change ck.en.locals.val.length ≤ xM.val; omega
    · change ck.en.locals.val.length ≤ xMo.val
      rw [hxMo]
      rw [hlocM'] at hl35
      simp at hl35
      omega
/-- What `motive_info` certifies about the family `i` and its motive info, read in the engine `en`,
world `W` and locals table `T`; its handles are fresh beyond `n0` locals. -/
def MotiveCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets) (n0 : Nat)
    (pqs : List (U32 × RawTerm)) (levels : Slice U32) (elim : U32) (i : inductive.Ind) (info : inductive.Info) :
    Prop :=
  ∃ (tyI eI : U32) (qsI : List (U32 × RawTerm)) (xM xMo : U32),
    info.indices.val.length = i.indices.val ∧
    InstPis W T Δ (termCell en.t.scope) i.d.ty pqs tyI ∧
    PiPeel W T Δ (termCell en.t.scope) gs tyI qsI eI ∧
    (∃ wF nF, (wF = eI ∨ WhnfCert W T Δ eI wF) ∧
      termCell en.t.scope wF.val = some nF ∧ ∀ a b, nF ≠ .Pi a b) ∧
    OpenedRun en.t.scope en.locals (info.indices.val ++ [info.major, info.motive])
      (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
        (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)]) ∧
    (∀ q ∈ qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
        (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)], n0 ≤ q.1.val) ∧
    TeleScoped (addQs (fun _ => False) pqs) qsI

theorem MotiveCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {n0 : Nat}
    {pqs : List (U32 × RawTerm)} {levels : Slice U32} {elim : U32} {i : inductive.Ind} {info : inductive.Info}
    (h : MotiveCert W T Δ en gs n0 pqs levels elim i info) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend en.t.scope en'.t.scope)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hgs : ∀ g, gs = some g → gs' = some g) :
    MotiveCert W' T' Δ en' gs' n0 pqs levels elim i info := by
  obtain ⟨tyI, eI, qsI, xM, xMo, h1, h2, h3, ⟨wF, nF, hw, hc, hnp⟩, h5, h6, h7⟩ := h
  exact ⟨tyI, eI, qsI, xM, xMo, h1, h2.mono hX hg hn, h3.mono hX hg hn hgs,
    ⟨wF, nF, hw.imp id (·.mono hX hg), hn.cells _ _ hc, hnp⟩, h5.grow hn hloc, h6, h7⟩

/-- The handles a motive info opens, in order. -/
def infoHandles (info : inductive.Info) : List U32 := info.indices.val ++ [info.major, info.motive]

theorem OpenedRun.append {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs ws : List U32} {qs rs : List (U32 × RawTerm)} (h1 : OpenedRun nodes locals vs qs)
    (h2 : OpenedRun nodes locals ws rs) (hlt : ∀ q ∈ qs, ∀ r ∈ rs, q.1.val < r.1.val) :
    OpenedRun nodes locals (vs ++ ws) (qs ++ rs) :=
  ⟨forall₂_append' h1.1 h2.1, List.pairwise_append.mpr ⟨h1.2, h2.2, hlt⟩⟩

/-- `inductive::motive_infos` loop (`inductive.rs:1526-1530`): each family of the block gets its motive
info in turn; all their handles are fresh locals in order. -/
theorem motive_infos_loop_ok (params levels : Slice U32) (elim : U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ind) (ck : check.Checker) (infos : alloc.vec.Vec inductive.Info)
      (out : (core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)) ×
        check.Checker),
      inductive.motive_infos_loop params levels iter ck elim infos = Result.ok out →
      ∀ infos' ck', out = (.Ok infos', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → (∀ i ∈ sliceRest iter, i.d.ty.val < termLen ck.en.t.scope) →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs →
      ∀ qs, OpenedRun ck.en.t.scope ck.en.locals (infos.val.flatMap infoHandles) qs →
      (∀ q ∈ pqs, q.1.val < ck.en.locals.val.length) →
      LocalsScoped ck.en.t.scope ck.en.locals.val (addQs (fun _ => False) pqs) →
      (∀ i ∈ sliceRest iter, RawScoped ck.en.t.scope i.d.ty (fun _ => False)) →
      GadgetsInv ck.en.t rows ck.gadgets →
      ∃ G' rest qs', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
        infos'.val = infos.val ++ rest ∧
        List.Forall₂ (fun i info => ∃ n0, ck.en.locals.val.length ≤ n0 ∧
          MotiveCert (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets n0 pqs levels elim i info)
          (sliceRest iter) rest ∧
        OpenedRun ck'.en.t.scope ck'.en.locals (infos'.val.flatMap infoHandles) (qs ++ qs') ∧
        (∀ q ∈ qs', ck.en.locals.val.length ≤ q.1.val) ∧
        NewLocalsReplayed ck.en ck'.en G' Δ := by
  partial_induct inductive.motive_infos_loop
  intro loop ih iter ck infos out h infos' ck' hout G Δ hinv ho htys pqs hps qs hopen hpl hL hcls hgI
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨G, [], [], QuotePost.refl hinv ho, hgI, .inl rfl, by simp, .nil, by simpa using hopen,
      (fun _ hq => by cases hq), .of_same_locals rfl⟩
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
      obtain ⟨G1, tyI, eI, qsI, xM, xMo, hq1, hgI1, hstab1, h1, h2, h3, h4, h5, h6, h7, hrep1⟩ :=
        motive_info_ok hmi hinv ho (htys i (by rw [hcons]; exact List.mem_cons_self)) hps hL
          (hcls i (by rw [hcons]; exact List.mem_cons_self)) hgI
      obtain ⟨infos1, hpush, h⟩ := bind_eq_ok h
      have hiv := Layered.Nbe.vec_push hpush
      have hl1 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by
        obtain ⟨ad, had⟩ := hq1.locals; rw [had]; simp
      have hopen1 : OpenedRun ck1.en.t.scope ck1.en.locals (infos1.val.flatMap infoHandles)
          (qs ++ (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
            (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)])) := by
        rw [hiv, List.flatMap_append]
        refine (hopen.grow hq1.xN hq1.locals).append (by simpa [infoHandles] using h5) (fun q hq r hr => ?_)
        obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hq
        have := hv.lt_len
        have := h6 r hr
        omega
      obtain ⟨G', rest, qs', hqR, hgIR, hstabR, hinfR, hforR, hopenR, hfreshR, hrepR⟩ :=
        ih _ _ _ _ h infos' ck' rfl G1 Δ hq1.inv hq1.outer
          (fun j hj => hq1.lt ho (htys j (by rw [hcons]; exact List.mem_cons_of_mem _ hj)))
          pqs (hps.imp (fun _ _ hv => hv.grow hq1.xN hq1.locals)) _ hopen1
          (fun q hq => by
            obtain ⟨v, hv⟩ := forall₂_mem_right hps hq
            have := hv.lt_len
            omega)
          (hL.grow hq1.xN hq1.locals fun j hj => by
            obtain ⟨q, hq, rfl⟩ := hj.resolve_left id
            exact hpl q hq)
          (fun j hj => (hcls j (by rw [hcons]; exact List.mem_cons_of_mem _ hj)).mono hq1.xN fun _ h => h) hgI1
      refine ⟨G', info :: rest, (qsI ++ [(xM, majorRaw i.d.name levels.val pqs qsI),
          (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim)]) ++ qs', hq1.trans hqR,
        hgIR, hstab1.trans hstabR hq1.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context,
        by rw [hinfR, hiv]; simp, ?_, by simpa using hopenR, fun q hq => ?_, hrep1.trans hqR hrepR⟩
      · rw [hcons]
        refine .cons ⟨ck.en.locals.val.length, le_refl _,
          MotiveCert.mono (⟨tyI, eI, qsI, xM, xMo, h1, h2, h3, h4, h5, h6, h7⟩ : MotiveCert (engineWorld ck1.en)
            G1.locals Δ ck1.en ck1.gadgets ck.en.locals.val.length pqs levels elim i info) hqR.wx hqR.ghost.locals
            hqR.xN hqR.locals fun _ h => hstabR.keep h⟩
          (hforR.imp fun _ _ ⟨n0, hn0, hc⟩ => ⟨n0, Nat.le_trans hl1 hn0, hc⟩)
      · rcases List.mem_append.mp hq with hq | hq
        · exact h6 q hq
        · have := hfreshR q hq; omega
/-! ### Constructor fields -/

/-- `rb` peels `m` Π binders to reach `rbF`. -/
inductive PeelRaw : RawTerm → Nat → RawTerm → Prop
  | zero {r : RawTerm} : PeelRaw r 0 r
  | succ {ra rb rbF : RawTerm} {m : Nat} : PeelRaw rb m rbF → PeelRaw (.pi ra rb) (m + 1) rbF

/-- `Checker::telescope` instantiating a constructor type at the block's parameters
(`inductive.rs:ctor_fields`): the walk takes the next parameter for each Π binder while parameters
remain, and ends with the body after the peeled binders, instantiated at the parameters it took. -/
theorem tele_params_loop_ok (params : Slice U32) :
    ∀ (self : check.Checker) (next : inductive.ctor_fields.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = Result.ok out → next = params →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ pqs, List.Forall₂ (VarOK self.en.t.scope self.en.locals) params.val pqs →
      ∀ m, m ≤ params.val.length → values.val = params.val.take m →
      ∃ G' n rbF, QuotePost rows G Δ self.en ck'.en G' ∧ ck'.gadgets = self.gadgets ∧
        m ≤ n ∧ n ≤ params.val.length ∧ vs.val = params.val.take n ∧ PeelRaw rb (n - m) rbF ∧
        RawTermDenotes (termCell ck'.en.t.scope) rest
          (rbF.substBlock ((pqs.take n).map fun q => RawTerm.free q.1) 0) ∧
        ck'.en.locals = self.en.locals := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho rb hrb pqs hps m hm hvals
  subst next hout
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
  have hnv := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
  have hdv : (alloc.vec.Vec.deref values).val = params.val.take m := by
    rw [← hvals]; simp [alloc.vec.Vec.deref]
  have hlen : values.val.length = m := by rw [hvals]; simp; omega
  have hargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
      ((pqs.take m).map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args (forall₂_take' m hps)
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hps (List.mem_of_mem_take (by rw [hp]; exact List.mem_cons_self))
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  cases nv with
  | Pi a b =>
    subst n
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, -⟩ := subst_many_post hinv ho hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
    obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨og, hog1, ho3c⟩ := bind_eq_ok ho3c
    obtain ⟨o, ho2, ho3c⟩ := bind_eq_ok ho3c
    have ho3e := (Result.ok_injective ho3c).symm
    subst ho3e
    simp only [Prod.mk.injEq] at hcm'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcm'
    have hog : og = params.val[m]? := by
      rw [core_slice_get_eq hog1]; simp [alloc.vec.Vec.len, hlen]
    have copied : o = og := by
      cases og <;> exact (Result.ok_injective ho2).symm
    subst o
    have hrbS : RawTermDenotes (termCell t.scope) body (.pi ra rb1) := hrb.mono hqS.xN.cells
    cases ho3 : og with
    | none =>
      rw [ho3] at h
      simp only at h
      obtain ⟨⟨rest0, t1⟩, hsm2, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS2, hrS2⟩ := subst_many_post hqS.inv hqS.outer hloc hrbS
        (hargs.imp fun _ _ h => h.mono hqS.xN.cells) hsm2
      exact ⟨G, m, .pi ra rb1, hqS.trans hqS2, rfl, le_refl _, hm,
        hvals, by simpa using PeelRaw.zero, hrS2, rfl⟩
    | some v =>
      rw [ho3] at h
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      rw [ho3] at hog
      obtain ⟨hlt, hpv⟩ := List.getElem?_eq_some_iff.mp hog.symm
      obtain ⟨G', n', rbF, hqR, hgR, hle, hn', hvs, hpeel, hrR, hlocR⟩ :=
        ih _ _ _ _ _ h rfl vs rest ck' rfl G Δ hqS.inv hqS.outer rb1
          (hrb1.mono hqS.xN.cells) pqs (hps.imp fun _ _ hv => hv.grow hqS.xN hqS.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpv]; rfl)
      refine ⟨G', n', rbF, hqS.trans hqR, hgR, by omega, hn', hvs, ?_, hrR, hlocR⟩
      have hsub : n' - m = (n' - (m + 1)) + 1 := by omega
      rw [hsub]
      exact .succ hpeel
  | _ =>
    obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    obtain ⟨hqS, hrS⟩ := subst_many_post hinv ho hloc hrb hargs hsm
    exact ⟨G, m, rb, hqS, rfl, le_refl _, hm, hvals, by simpa using PeelRaw.zero, hrS, rfl⟩

/-- How a constructor's field telescope peels its Π binders from `rb`: each field local's type strips
the annotations of the gadgets `gs` the checker holds off the binder's domain instantiated at the fields
opened before it. -/
inductive FieldPeel (gs : Option inductive.Gadgets) :
    RawTerm → List (U32 × RawTerm) → List (U32 × RawTerm) → RawTerm → Prop
  | nil {r : RawTerm} {pre : List (U32 × RawTerm)} : FieldPeel gs r pre ([] : List _) r
  | cons {ra rb rbF : RawTerm} {pre qs : List (U32 × RawTerm)} {q : U32 × RawTerm} :
      (∃ g, gs = some g ∧
        Unannotates g.unary.val g.binary.val (ra.substBlock (pre.map fun q => RawTerm.free q.1) 0) q.2) →
      FieldPeel gs rb (pre ++ [q]) qs rbF → FieldPeel gs (.pi ra rb) pre (q :: qs) rbF

theorem FieldPeel.gadgets_mono {gs gs' : Option inductive.Gadgets} {r rbF : RawTerm}
    {pre qs : List (U32 × RawTerm)} (h : FieldPeel gs r pre qs rbF) (hgs : ∀ g, gs = some g → gs' = some g) :
    FieldPeel gs' r pre qs rbF := by
  induction h with
  | nil => exact .nil
  | cons hun _ ih =>
    obtain ⟨g, hg, hU⟩ := hun
    exact .cons ⟨g, hgs g hg, hU⟩ ih

/-- `Checker::telescope` opening a constructor's fields (`inductive.rs:ctor_fields`): each Π binder's
domain, instantiated at the fields so far and stripped of gadget annotations, becomes a fresh checked
local; the walk ends at the first body that is not a Π node, instantiated at all the fields. -/
theorem tele_fields_loop_ok :
    ∀ (self : check.Checker) (next : inductive.ctor_fields.closure_1) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = Result.ok out →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ qs, OpenedRun self.en.t.scope self.en.locals values.val qs →
      ∃ G' qs' rbF, QuotePost rows G Δ self.en ck'.en G' ∧ (GadgetsInv self.en.t rows self.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        GadgetsStep self ck' ∧
        OpenedRun ck'.en.t.scope ck'.en.locals vs.val (qs ++ qs') ∧ ValueFree ck'.en.locals qs' ∧
        (∀ q ∈ qs', self.en.locals.val.length ≤ q.1.val) ∧ FieldPeel ck'.gadgets rb qs qs' rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
        RawTermDenotes (termCell ck'.en.t.scope) rest
          (rbF.substBlock ((qs ++ qs').map fun q => RawTerm.free q.1) 0) ∧
        NewLocalsReplayed self.en ck'.en G' Δ := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h vs rest ck' hout G Δ hinv ho rb hrb qs hopen
  subst hout
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
  have hnv := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
  have hdv : (alloc.vec.Vec.deref values).val = values.val := by simp [alloc.vec.Vec.deref]
  have hargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
      (qs.map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args hopen.1
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    have hl : 0 < qs.length := by
      rw [← hopen.1.length_eq]
      exact Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 (List.getElem_mem hl)
    have := hv.lt_len
    rw [hnil] at this
    simp at this
  cases nv with
  | Pi a b =>
    subst n
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, hrd⟩ := subst_many_post hinv ho hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
    obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨⟨a1, ckU⟩, hun, ho3c⟩ := bind_eq_ok ho3c
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨g, rfl, hsome, hnone, hunr⟩ := unannotated_ok hqS.outer.store.terms.store hun
    have hgg : GadgetsInv self.en.t rows self.gadgets → GadgetsInv t rows (some g) := fun hgI =>
      gadgets_after (ck := { self with en := { self.en with t := t } }) hqS.outer.store.terms.store hqS.outer.env.table
        (hgI.mono hqS.xN hqS.xL) hsome hnone
    obtain ⟨⟨r1, ck2⟩, hcl, ho3c⟩ := bind_eq_ok ho3c
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    cases r1 with
    | Err _ =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, -⟩ := hcm'
      subst hc1 hc2
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, -⟩ := hcm'
      subst hc1 hc2
      obtain ⟨ra1, hra1, hUn⟩ := hunr _ hrd
      obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hrep2⟩ :=
        checked_local_ok (ck := { ({ self with en := { self.en with t := t } } : check.Checker) with
          gadgets := some g }) hqS.inv hqS.outer hcl
      have hloc2' : ck2.en.locals.val = self.en.locals.val ++ [(a1, none)] := hloc2
      have hxlen' : x.val = self.en.locals.val.length := hxlen
      have hq2' : QuotePost rows G Δ { self.en with t := t } ck2.en G2 := hq2
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
      have hvx : VarOK ck2.en.t.scope ck2.en.locals val (x, ra1) :=
        ⟨a1, none, hcellx, hlocx, hra1.mono hx2.cells⟩
      have hq02 := hqS.trans hq2'
      have hrun1 : OpenedRun ck2.en.t.scope ck2.en.locals values1.val (qs ++ [(x, ra1)]) := by
        rw [hv1v]
        refine (hopen.grow hq02.xN hq02.locals).push hvx ?_
        intro p hp
        obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
        have := hv.lt_len
        rw [hxlen']
        omega
      obtain ⟨G', qs', rbF, hqR, hgR, hstabR, hrunR, freeR, hfreshR, hpeelR, hnpR, hrR, hrepR⟩ :=
        ih _ _ _ _ _ h vs rest ck' rfl G2 Δ hq2'.inv hq2'.outer rb1 (hrb1.mono hq02.xN.cells) _ hrun1
      have hl02 : self.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [hloc2']; simp
      have free : ValueFree ck'.en.locals ((x, ra1) :: qs') := by
        intro q hq ty v hit
        rcases List.mem_cons.mp hq with rfl | mem
        · obtain ⟨added, ext⟩ := hqR.locals
          change ck'.en.locals.val[x.val]? = _ at hit
          rw [ext, List.getElem?_append_left hvx.lt_len, hlocx] at hit
          cases hit
          rfl
        · exact freeR q mem ty v hit
      have hstep0 : GadgetsStep self ck' :=
        GadgetsStep.trans
          (GadgetsStep.trans (.inl (rfl : ({ self with en := { self.en with t := t } } : check.Checker).gadgets = self.gadgets))
            (GadgetsStep.of_call (c := { self with en := { self.en with t := t } }) (d := ck2)
              hsome hnone hg2 hqS.outer.store.terms.store hq2'.outer.store.terms.store hq2'.xN hq2'.xL hq2'.env hq2'.context)
            hqS.outer.store.terms.store hq2'.outer.store.terms.store hq2'.xN hq2'.xL hq2'.env hq2'.context)
          hstabR hq2'.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context
      refine ⟨G', (x, ra1) :: qs', rbF, hq02.trans hqR, fun hgI => hgR ((hgg hgI).of_eq hg2 hq2'.xN hq2'.xL),
        hstep0, by simpa using hrunR, free, fun q hq => ?_,
        .cons ⟨g, hstabR.keep hg2, hUn⟩ (by simpa using hpeelR), hnpR, by simpa using hrR,
        (NewLocalsReplayed.of_push hloc2' hrep2).trans hqR hrepR⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · change self.en.locals.val.length ≤ x.val; omega
      · have := hfreshR q hq; omega
  | _ =>
    obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    obtain ⟨hqS, hrS⟩ := subst_many_post hinv ho hloc hrb hargs hsm
    have hnpB : ∀ a b, rb ≠ .pi a b := by
      intro a b hab
      subst hab
      cases hrb with
      | pi hc _ _ =>
        rw [hcell] at hc
        obtain rfl := Option.some.inj hc
        simp only [reduceCtorEq, and_false, false_and, exists_false] at hnv
    exact ⟨G, [], rb, hqS, fun hgI => hgI.mono hqS.xN hqS.xL, .inl rfl,
      by simpa using hopen.grow hqS.xN hqS.locals, (fun _ hq => by cases hq), fun _ hq => (by cases hq),
      .nil, hnpB, by simpa using hrS, .of_same_locals rfl⟩

/-- `Checker::telescope` reopening a recursive field's type in `minor_premise` once the opened
handles are used up: each further Π binder opens a fresh checked local at its unannotated domain. -/
theorem rec_tail_loop_ok (opened : alloc.vec.Vec U32) :
    ∀ (self : check.Checker) (next : inductive.minor_premise.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = Result.ok out → next = opened →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ qs, List.Forall₂ (VarOK self.en.t.scope self.en.locals) values.val qs →
        opened.val.length ≤ values.val.length →
      ∃ G' ws qs' rbF, QuotePost rows G Δ self.en ck'.en G' ∧ (GadgetsInv self.en.t rows self.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        GadgetsStep self ck' ∧
        vs.val = values.val ++ ws ∧ OpenedRun ck'.en.t.scope ck'.en.locals ws qs' ∧
        (∀ q ∈ qs', self.en.locals.val.length ≤ q.1.val) ∧ FieldPeel ck'.gadgets rb qs qs' rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
        RawTermDenotes (termCell ck'.en.t.scope) rest
          (rbF.substBlock ((qs ++ qs').map fun q => RawTerm.free q.1) 0) ∧
        NewLocalsReplayed self.en ck'.en G' Δ := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho rb hrb qs hvq hge
  subst next hout
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
  have hnv := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
  have hdv : (alloc.vec.Vec.deref values).val = values.val := by simp [alloc.vec.Vec.deref]
  have hargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
      (qs.map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args hvq
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hvq (by rw [hp]; exact List.mem_cons_self)
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  cases nv with
  | Pi a b =>
    subst n
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, hrd⟩ := subst_many_post hinv ho hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
    obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    split at ho3c
    · rename_i hlt
      simp only [alloc.vec.Vec.len] at hlt
      scalar_tac
    obtain ⟨⟨a1, ckU⟩, hun, ho3c⟩ := bind_eq_ok ho3c
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    obtain ⟨g, rfl, hsome, hnone, hunr⟩ := unannotated_ok hqS.outer.store.terms.store hun
    have hgg : GadgetsInv self.en.t rows self.gadgets → GadgetsInv t rows (some g) := fun hgI =>
      gadgets_after (ck := { self with en := { self.en with t := t } }) hqS.outer.store.terms.store hqS.outer.env.table
        (hgI.mono hqS.xN hqS.xL) hsome hnone
    obtain ⟨⟨r1, ck2⟩, hcl, ho3c⟩ := bind_eq_ok ho3c
    simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
    cases r1 with
    | Err _ =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcm'
      subst hc1 hc2 hc3
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcm'
      subst hc1 hc2 hc3
      obtain ⟨ra1, hra1, hUn⟩ := hunr _ hrd
      obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, hg2, G2, hq2, hrep2⟩ :=
        checked_local_ok (ck := { ({ self with en := { self.en with t := t } } : check.Checker) with
          gadgets := some g }) hqS.inv hqS.outer hcl
      have hloc2' : ck2.en.locals.val = self.en.locals.val ++ [(a1, none)] := hloc2
      have hxlen' : x.val = self.en.locals.val.length := hxlen
      have hq2' : QuotePost rows G Δ { self.en with t := t } ck2.en G2 := hq2
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
      have hvx : VarOK ck2.en.t.scope ck2.en.locals val (x, ra1) :=
        ⟨a1, none, hcellx, hlocx, hra1.mono hx2.cells⟩
      have hq02 := hqS.trans hq2'
      have hvq1 : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals) values1.val (qs ++ [(x, ra1)]) := by
        rw [hv1v]
        exact forall₂_append' (hvq.imp fun _ _ hv => hv.grow hq02.xN hq02.locals) (.cons hvx .nil)
      obtain ⟨G', ws, qs', rbF, hqR, hgR, hstabR, hvsR, hrunR, hfreshR, hpeelR, hnpR, hrR, hrepR⟩ :=
        ih _ _ _ _ _ h rfl vs rest ck' rfl G2 Δ hq2'.inv hq2'.outer rb1 (hrb1.mono hq02.xN.cells) _ hvq1 (by rw [hv1v]; simp; omega)
      have hl2 : ck2.en.locals.val.length = x.val + 1 := by rw [hloc2', hxlen']; simp
      have hvxR : VarOK ck'.en.t.scope ck'.en.locals val (x, ra1) := hvx.grow hqR.xN hqR.locals
      have hstep0 : GadgetsStep self ck' :=
        GadgetsStep.trans
          (GadgetsStep.trans (.inl (rfl : ({ self with en := { self.en with t := t } } : check.Checker).gadgets = self.gadgets))
            (GadgetsStep.of_call (c := { self with en := { self.en with t := t } }) (d := ck2)
              hsome hnone hg2 hqS.outer.store.terms.store hq2'.outer.store.terms.store hq2'.xN hq2'.xL hq2'.env hq2'.context)
            hqS.outer.store.terms.store hq2'.outer.store.terms.store hq2'.xN hq2'.xL hq2'.env hq2'.context)
          hstabR hq2'.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context
      refine ⟨G', val :: ws, (x, ra1) :: qs', rbF, hq02.trans hqR,
        fun hgI => hgR ((hgg hgI).of_eq hg2 hq2'.xN hq2'.xL),
        hstep0, by rw [hvsR, hv1v]; simp,
        ⟨.cons hvxR hrunR.1, List.Pairwise.cons (fun q hq => ?_) hrunR.2⟩, fun q hq => ?_,
        .cons ⟨g, hstabR.keep hg2, hUn⟩ (by simpa using hpeelR), hnpR, by simpa using hrR,
        (NewLocalsReplayed.of_push hloc2' hrep2).trans hqR hrepR⟩
      · have := hfreshR q hq; change x.val < q.1.val; omega
      · rcases List.mem_cons.mp hq with rfl | hq
        · change self.en.locals.val.length ≤ x.val; omega
        · have := hfreshR q hq; omega
  | _ =>
    obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    obtain ⟨hqS, hrS⟩ := subst_many_post hinv ho hloc hrb hargs hsm
    have hnpB : ∀ a b, rb ≠ .pi a b := by
      intro a b hab
      subst hab
      cases hrb with
      | pi hc _ _ =>
        rw [hcell] at hc
        obtain rfl := Option.some.inj hc
        simp only [reduceCtorEq, and_false, false_and, exists_false] at hnv
    exact ⟨G, [], [], rb, hqS, fun hgI => hgI.mono hqS.xN hqS.xL, .inl rfl, by simp, ⟨.nil, .nil⟩, fun _ hq => (by cases hq), .nil,
      hnpB, by simpa using hrS, .of_same_locals rfl⟩

/-- `Checker::telescope` reopening a recursive field's type in `minor_premise`
(`inductive.rs:1563-1570`): the leading Π binders take the opened handles (the parameters and earlier
fields), and the binders after them open fresh checked locals at their unannotated domains. -/
theorem rec_field_tele_loop_ok (opened : alloc.vec.Vec U32) :
    ∀ (k : Nat) (self : check.Checker) (next : inductive.minor_premise.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = Result.ok out → next = opened →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ oqs, List.Forall₂ (VarOK self.en.t.scope self.en.locals) opened.val oqs →
      ∀ m, m ≤ opened.val.length → values.val = opened.val.take m → opened.val.length - m = k →
      ∃ G' n ws qs' rbM rbF, QuotePost rows G Δ self.en ck'.en G' ∧ (GadgetsInv self.en.t rows self.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        GadgetsStep self ck' ∧
        m ≤ n ∧ n ≤ opened.val.length ∧ (n < opened.val.length → ws = []) ∧
        vs.val = opened.val.take n ++ ws ∧ OpenedRun ck'.en.t.scope ck'.en.locals ws qs' ∧
        (∀ q ∈ qs', self.en.locals.val.length ≤ q.1.val) ∧ PeelRaw rb (n - m) rbM ∧
        FieldPeel ck'.gadgets rbM (oqs.take n) qs' rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
        RawTermDenotes (termCell ck'.en.t.scope) rest
          (rbF.substBlock ((oqs.take n ++ qs').map fun q => RawTerm.free q.1) 0) ∧
        NewLocalsReplayed self.en ck'.en G' Δ := by
  intro k
  induction k with
  | zero =>
    intro self next values body out h hnext vs rest ck' hout G Δ hinv ho rb hrb oqs hos m hm hvals hk
    have hlen : values.val.length = m := by rw [hvals]; simp; omega
    have hmo : ¬ m < opened.val.length := by omega
    have hmeq : m = opened.val.length := by omega
    have hvq : List.Forall₂ (VarOK self.en.t.scope self.en.locals) values.val (oqs.take m) := by
      rw [hvals]; exact forall₂_take' m hos
    obtain ⟨G', ws, qs', rbF, hqR, hgR, hstabR, hvsR, hrunR, hfreshR, hpeelR, hnpR, hrR, hrepR⟩ :=
      rec_tail_loop_ok opened self next values body out h hnext
        vs rest ck' hout G Δ hinv ho rb hrb _ hvq (by omega)
    exact ⟨G', m, ws, qs', rb, rbF, hqR, hgR, hstabR, le_refl _, hm, fun h => absurd h hmo, by rw [hvsR, hvals],
      hrunR, hfreshR, by simpa using PeelRaw.zero, hpeelR, hnpR, hrR, hrepR⟩
  | succ k ih =>
    intro self next values body out h hnext vs rest ck' hout G Δ hinv ho rb hrb oqs hos m hm hvals hk
    have hlen : values.val.length = m := by rw [hvals]; simp; omega
    have hmo : m < opened.val.length := by omega
    unfold check.Checker.telescope_loop at h
    subst next hout
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, hview, h⟩ := bind_eq_ok h
    obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
    have hnv := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
    have hdv : (alloc.vec.Vec.deref values).val = opened.val.take m := by
      rw [← hvals]; simp [alloc.vec.Vec.deref]
    have hargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
        ((oqs.take m).map fun q => RawTerm.free q.1) := by
      rw [hdv]; exact varOK_args (forall₂_take' m hos)
    have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
      intro hne hnil
      rw [hdv] at hne
      obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨q, hq⟩ := forall₂_mem_left hos (List.mem_of_mem_take (by rw [hp]; exact List.mem_cons_self))
      have := hq.lt_len
      rw [hnil] at this
      simp at this
    cases nv with
    | Pi a b =>
      subst n
      obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
      obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨hqS, -⟩ := subst_many_post hinv ho hloc hra hargs hsm
      obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      unfold inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hcm
      obtain ⟨o3, ho3c, hcm⟩ := bind_eq_ok hcm
      have hcm' := Result.ok_injective hcm
      simp only [Aeneas.Std.uncurry_apply_pair] at ho3c
      split at ho3c
      swap
      · rename_i hge
        simp only [alloc.vec.Vec.len] at hge
        scalar_tac
      obtain ⟨v, hv, ho3c⟩ := bind_eq_ok ho3c
      have hv' := Layered.Nbe.Physical.vec_index_usize_eq hv
      have ho3e := (Result.ok_injective ho3c).symm
      subst ho3e
      simp only [Prod.mk.injEq] at hcm'
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcm'
      subst hc1 hc2 hc3
      simp only at h
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have hvi : opened.val[m]? = some v := by
        have : (alloc.vec.Vec.len values).val = m := by simp [alloc.vec.Vec.len, hlen]
        rw [this] at hv'; exact hv'
      obtain ⟨hlt, hpv⟩ := List.getElem?_eq_some_iff.mp hvi
      obtain ⟨G', n', ws, qs', rbM, rbF, hqR, hgR, hstabR, hle, hn', hws, hvs, hrunR, hfreshR, hpeel, hfp, hnp,
          hrR, hrepR⟩ :=
        ih _ _ _ _ _ h rfl vs rest ck' rfl G Δ hqS.inv hqS.outer rb1
          (hrb1.mono hqS.xN.cells) oqs (hos.imp fun _ _ hv => hv.grow hqS.xN hqS.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpv]; rfl) (by omega)
      have hlS : self.en.locals.val.length ≤ ({ self.en with t := t } : nbe.Engine).locals.val.length :=
        le_refl _
      refine ⟨G', n', ws, qs', rbM, rbF, hqS.trans hqR, fun hgI => hgR (hgI.mono hqS.xN hqS.xL), GadgetsStep.trans (.inl (rfl : ({ self with en := { self.en with t := t } } : check.Checker).gadgets = self.gadgets)) hstabR hqS.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context, by omega, hn', hws, hvs, hrunR,
        fun q hq => le_trans hlS (hfreshR q hq), ?_, hfp, hnp, hrR, hrepR⟩
      have hsub : n' - m = (n' - (m + 1)) + 1 := by omega
      rw [hsub]
      exact .succ hpeel
    | _ =>
      obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS, hrS⟩ := subst_many_post hinv ho hloc hrb hargs hsm
      have hnpB : ∀ a b, rb ≠ .pi a b := by
        intro a b hab
        subst hab
        cases hrb with
        | pi hc _ _ =>
          rw [hcell] at hc
          obtain rfl := Option.some.inj hc
          simp only [reduceCtorEq, and_false, false_and, exists_false] at hnv
      exact ⟨G, m, [], [], rb, rb, hqS, fun hgI => hgI.mono hqS.xN hqS.xL, .inl rfl, le_refl _, hm, fun _ => rfl, by simp [hvals], ⟨.nil, .nil⟩,
        fun _ hq => (by cases hq), by simpa using PeelRaw.zero, .nil, hnpB, by simpa using hrS, .of_same_locals rfl⟩

/-- `inductive.rs:ctor_fields`: the constructor type peels one Π binder per block parameter,
instantiated at the parameters; the remaining Π binders open fresh checked field locals, and the
returned type is the final body instantiated at the parameters and the fields. -/
theorem ctor_fields_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} {fields : alloc.vec.Vec U32} {ret : U32}
    (h : inductive.ctor_fields ck c params = Result.ok (.Ok (fields, ret), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    {rc : RawTerm} (hrc : RawTermDenotes (termCell ck.en.t.scope) c.d.ty rc)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs) :
    ∃ G' rbP qs rbF, QuotePost rows G Δ ck.en ck'.en G' ∧ (GadgetsInv ck.en.t rows ck.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
      GadgetsStep ck ck' ∧
      PeelRaw rc params.val.length rbP ∧
      (∃ h, RawTermDenotes (termCell ck'.en.t.scope) h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) ∧
      OpenedRun ck'.en.t.scope ck'.en.locals fields.val qs ∧ ValueFree ck'.en.locals qs ∧
      (∀ q ∈ qs, ck.en.locals.val.length ≤ q.1.val) ∧
      FieldPeel ck'.gadgets (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) ([] : List _) qs rbF ∧ (∀ a b, rbF ≠ .pi a b) ∧
      RawTermDenotes (termCell ck'.en.t.scope) ret (rbF.substBlock (qs.map fun q => RawTerm.free q.1) 0) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  unfold inductive.ctor_fields check.Checker.telescope at h
  obtain ⟨⟨r, ck1⟩, h1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨ps, ty⟩ := val
    change (if ps.len < params.len then _ else _) = _ at h
    split at h
    · obtain ⟨e, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · rename_i hge
      obtain ⟨G1, n, rbP, hq1, hg1, -, hn, hvs, hpeel, hr1, hloc1⟩ :=
        tele_params_loop_ok params _ _ _ _ _ h1 rfl ps ty ck1 rfl G Δ hinv ho rc hrc pqs hps 0
          (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
      have hlen : ps.val.length = n := by
        rw [hvs, List.length_take]; omega
      have hge' : params.val.length ≤ ps.val.length := by
        simp only [alloc.vec.Vec.len, Slice.len] at hge; scalar_tac
      have hnl : n = params.val.length := by omega
      subst hnl
      have hpl : pqs.length = params.val.length := hps.length_eq.symm
      rw [List.take_of_length_le (by omega)] at hr1
      obtain ⟨G', qs, rbF, hq2, hgR, hstabR, hrun, free, hfr, hfp, hnp, hr2, hrep2⟩ :=
        tele_fields_loop_ok _ _ _ _ _ h fields ret ck' rfl G1 Δ hq1.inv hq1.outer _ hr1 ([] : List _)
          ⟨.nil, .nil⟩
      refine ⟨G', rbP, qs, rbF, hq1.trans hq2, fun hgI => hgR (hgI.of_eq hg1 hq1.xN hq1.xL), GadgetsStep.trans (.inl hg1) hstabR hq1.outer.store.terms.store hq2.outer.store.terms.store hq2.xN hq2.xL hq2.env hq2.context,
        by simpa using hpeel, ⟨_, hr1.mono hq2.xN.cells⟩, by simpa using hrun, free, fun q hq => ?_,
        hfp, hnp, by simpa using hr2, (NewLocalsReplayed.of_same_locals hloc1).trans hq2 hrep2⟩
      have := hfr q hq
      have := hq1.locals
      obtain ⟨added, hadd⟩ := this
      have : ck.en.locals.val.length ≤ ck1.en.locals.val.length := by rw [hadd]; simp
      omega

end Layered.Check

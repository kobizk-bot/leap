import Layered.Check.InstallDecls
import Layered.Check.QuotientDeclareSound
import Layered.Check.QuotientReplayFrame
import Layered.Check.RawDecls
import Layered.Check.WorkerRetry
import Layered.Check.StageLit
import Layered.Check.ValidateFrameProof
import Layered.Nbe.Physical.EngineTermsFrame
import Layered.Check.CallFacts

/-!
# Closed Declarations across `quotient::declare` (`quotient.rs:44-77`)

A quotient primitive's type is compared with the canonical signature of its kind, whose constants are the
prerequisites `Quot`, `Quot.mk` and `Eq` that `check_primitive` reads as declared rows, and which has no literal.
The checks intern the prerequisites' names and grow the term store, so the older rows and marks keep their
declarations and spellings, and the inserted row names only declared constants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Constants and literals of a decoded term -/

/-- The constants a raw term names. -/
def rawConsts : RawTerm → List U32
  | .const n _ => [n]
  | .app f a => rawConsts f ++ rawConsts a
  | .lam t b => rawConsts t ++ rawConsts b
  | .pi t b => rawConsts t ++ rawConsts b
  | .letE t v b => rawConsts t ++ rawConsts v ++ rawConsts b
  | .proj n _ s => n :: rawConsts s
  | _ => []

/-- Whether a raw term has a literal. -/
def rawLit : RawTerm → Bool
  | .natLit _ => true
  | .strLit _ => true
  | .app f a => rawLit f || rawLit a
  | .lam t b => rawLit t || rawLit b
  | .pi t b => rawLit t || rawLit b
  | .letE t v b => rawLit t || rawLit v || rawLit b
  | .proj _ _ s => rawLit s
  | _ => false

/-- Every node below a decoded root decodes to a subterm of the root's term. -/
theorem raw_below {nodes : Nat → Option expr_ast.Node} {root : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes root raw) {e : U32} (hb : NodeBelow nodes root e) :
    ∃ sub, RawTermDenotes nodes e sub ∧ (∀ n ∈ rawConsts sub, n ∈ rawConsts raw) ∧
      (rawLit sub = true → rawLit raw = true) := by
  induction hb with
  | root => exact ⟨raw, hr, fun _ h => h, id⟩
  | child _ cell mem ih =>
    obtain ⟨sub, hs, hc, hl⟩ := ih
    cases hs with
    | bound hx | free hx | sort hx | const hx | natLit hx | strLit hx =>
      rw [cell] at hx; cases hx; simp [nodeChildren] at mem
    | app hx hf ha =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, hf, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, ha, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | lam hx hf ha =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, hf, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, ha, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | pi hx hf ha =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, hf, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, ha, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | letE hx ht hv hb' =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_, ht, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, hv, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, hb', fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | proj hx hs' =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact ⟨_, hs', fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩

/-- A constant named below a decoded root is a constant of its term. -/
theorem raw_reach {nodes : Nat → Option expr_ast.Node} {root : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes root raw) {n : U32} (h : ConstReach nodes root n) : n ∈ rawConsts raw := by
  have path : ∃ e x, NodeBelow nodes root e ∧ nodes e.val = some x ∧ n ∈ nodeConsts x := by
    clear hr
    induction h with
    | here hx hn => exact ⟨_, _, .root, hx, hn⟩
    | child hx hc _ ih =>
      obtain ⟨e, x, hb, hex, hn⟩ := ih
      exact ⟨e, x, hb.lift hx hc, hex, hn⟩
  obtain ⟨e, x, hb, hex, hn⟩ := path
  obtain ⟨sub, hs, hc, -⟩ := raw_below hr hb
  apply hc
  cases hs with
  | const hx => rw [hex] at hx; cases hx; simpa [nodeConsts, rawConsts] using hn
  | proj hx _ => rw [hex] at hx; cases hx; simp only [nodeConsts, List.mem_singleton] at hn; simp [rawConsts, hn]
  | bound hx | free hx | sort hx | natLit hx | strLit hx | app hx _ _ | lam hx _ _ | pi hx _ _ | letE hx _ _ _ =>
    rw [hex] at hx; cases hx; simp [nodeConsts] at hn

/-- A literal below a decoded root is a literal of its term. -/
theorem raw_literal {nodes : Nat → Option expr_ast.Node} {root : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes root raw) {nm : Lean.Name} (h : LiteralAt nodes root nm) : rawLit raw = true := by
  obtain ⟨e, hb, needs⟩ := h
  obtain ⟨sub, hs, -, hl⟩ := raw_below hr hb
  apply hl
  rcases needs with ⟨⟨k, cell⟩, -⟩ | ⟨⟨x, cell⟩, -⟩ <;> cases hs <;> simp_all [rawLit]

theorem quotSig_noLit (kind : Str) (quot mk eq u v : U32) : rawLit (quotSigRaw kind quot mk eq u v) = false := by
  unfold quotSigRaw
  split_ifs <;> rfl

theorem quotSig_consts {kind : Str} {quot mk eq u v n : U32}
    (hkind : kind = toStr "type" ∨ kind = toStr "ctor" ∨ kind = toStr "lift" ∨ kind = toStr "ind")
    (h : n ∈ rawConsts (quotSigRaw kind quot mk eq u v)) :
    (kind ≠ toStr "type" ∧ n = quot) ∨ ((kind = toStr "lift" ∨ kind = toStr "ind") ∧ n = mk) ∨ n = eq := by
  unfold quotSigRaw at h
  split_ifs at h with h1 h2 h3
  · simp [quotTypeRaw, quotRelRaw, rawConsts] at h
  · simp only [quotCtorRaw, quotRelRaw, rawConsts, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    exact .inl ⟨h1, h⟩
  · simp only [quotLiftRaw, quotRelRaw, rawConsts, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_append] at h
    rcases h with h | h
    · exact .inr (.inr h)
    · exact .inl ⟨h1, h⟩
  · have hind : kind = toStr "ind" := by
      rcases hkind with h' | h' | h' | h'
      · exact absurd h' h1
      · exact absurd h' h2
      · exact absurd h' h3
      · exact h'
    simp only [quotIndRaw, quotRelRaw, rawConsts, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_append] at h
    rcases h with h | h | h
    · exact .inl ⟨h1, h⟩
    · exact .inr (.inl ⟨.inr hind, h⟩)
    · exact .inl ⟨h1, h⟩

/-! ### Interning names -/

/-- Interning names keeps the declarations and the name tables, and only adds names. -/
def NameStep (ev ev' : env.Environment) : Prop :=
  DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NameTablesOK ev' ∧ ArenaExtends ev.names ev'.names ∧
    ArenaExtends ev.name_keys ev'.name_keys

theorem NameStep.refl {ev : env.Environment} (hnt : NameTablesOK ev) : NameStep ev ev :=
  ⟨DeclsKept.refl ev, NamesGrow.refl ev, hnt, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem NameStep.trans {a b c : env.Environment} (h1 : NameStep a b) (h2 : NameStep b c) : NameStep a c := by
  have hc : c.checking_cache = a.checking_cache ∨ c.checking_cache = none := by
    rcases h2.1.2 with e2 | e2
    · rcases h1.1.2 with e1 | e1
      · exact .inl (e2.trans e1)
      · exact .inr (e2.trans e1)
    · exact .inr e2
  exact ⟨⟨h2.1.1.trans h1.1.1, hc⟩, h1.2.1.trans h2.2.1, h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

theorem NameStep.of_str {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : NameStep ev ev' := by
  obtain ⟨hk, hg, hkeep, -⟩ := str_name_interns h
  obtain ⟨hnt', -, -, xk⟩ := str_name_tables hnt hc h
  exact ⟨hk, hg, hnt', (hkeep hnt.1).2, xk⟩

theorem name_loop_step (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (out : U32 × env.Environment),
      NameTablesOK ev → ev.compact_name_intern = none →
      env.Environment.name_loop s ev bytes n start i = Result.ok out → NameStep ev out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out hnt hc h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact NameStep.refl hnt)
    | exact ih _ _ _ _ _ hnt hc h
    | exact (NameStep.of_str hnt hc ‹env.Environment.str_name _ _ _ = Result.ok _›).trans
        (ih _ _ _ _ _ (NameStep.of_str hnt hc ‹env.Environment.str_name _ _ _ = Result.ok _›).2.2.1
          (str_name_compact hc ‹env.Environment.str_name _ _ _ = Result.ok _›) h)

theorem env_name_step {ev ev' : env.Environment} {s : Str} {n : U32} (hnt : NameTablesOK ev)
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NameStep ev ev' := by
  unfold env.Environment.name at h
  unwind h
  · exact name_loop_step s _ ev 0#u32 0#usize 0#usize (n, ev') hnt hc h
  · cases Result.ok_injective h; exact NameStep.refl hnt

theorem NameStep.spelled {ev ev' : env.Environment} (hs : NameStep ev ev') (hnt : NameTablesOK ev) {nm : Lean.Name}
    (hnm : nm ∈ strLitNames) (sp : Spelled ev nm) : Spelled ev' nm :=
  Spelled.intern hnt hs.2.2.1 hs.1.1 hs.2.2.2.1 hs.2.2.2.2 hs.2.1 (strLit_fixed nm hnm) sp

/-! ### The term store across the checks -/

theorem infer_sort_nodes {stage checked : check.Checker} {ty l : U32}
    (call : check.Checker.infer_sort stage ty true = Result.ok (.Ok l, checked))
    (store : StoreOK stage.en.t.u.levels stage.en.t.scope) (levels : LevelArenaWF stage.en.t.u.levels)
    (inst : InstOK stage.en.t) :
    TermArenasExtend stage.en.t.scope checked.en.t.scope ∧ StoreOK checked.en.t.u.levels checked.en.t.scope ∧
      LevelArenaWF checked.en.t.u.levels ∧ InstOK checked.en.t := by
  obtain ⟨mid, normalized, v, w, inferred, head, writes⟩ := infer_sort_level_steps call
  have kept := (engine_whnf_terms_frame head).trans (engine_infer_terms_frame inferred)
  rw [kept] at writes
  obtain ⟨scope, store', levels', memo, -⟩ := writes.ok store levels inst
  refine ⟨?_, store', levels', memo⟩
  rw [scope]
  exact TermArenasExtend.refl _


theorem check_primitive_grows {cfg : limits.Config} {input output : parse.Input} {d : env.Decl} {kind : Str} {quot mk : U32}
    {eq : Option U32} (run : quotient.check_primitive cfg input d kind quot mk eq = Result.ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (termCell input.t.scope) d.ty T) :
    TermArenasExtend input.t.scope output.t.scope ∧ StoreOK output.t.u.levels output.t.scope ∧
      LevelArenaWF output.t.u.levels ∧ InstOK output.t := by
  obtain ⟨start, s, ps, base, stage, checked, l, -, -, -, -, -, store6, levels6, inst6, nodes6, -, -, sorted, hout⟩ :=
    quotient_primitive_sort_entry run store levels inst rows type
  obtain ⟨nodes7, s7, l7, i7⟩ := infer_sort_nodes sorted store6 levels6 inst6
  rw [hout]
  exact ⟨nodes6.trans nodes7, s7, l7, i7⟩

/-! ### Marks across a growing store -/

theorem DepClosed.present {a : parse.Input} (h : DepClosed a) {u : U32} (hm : DepMarked a u) :
    ∃ x, termCell a.t.scope u.val = some x := by
  unfold DepClosed at h
  unfold DepMarked at hm
  cases hr : a.recording_deps
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h hm
    exact (h.present u hm).resolve_left List.not_mem_nil
  · simp only [hr, ↓reduceIte] at h hm
    exact (h.1.2 u hm).resolve_left List.not_mem_nil


theorem nodeBelow_back {a b : scope_backend.Storage} {root e : U32}
    (growth : TermArenasExtend a b) {raw : RawTerm} (decoded : RawTermDenotes (termCell a) root raw)
    (below : NodeBelow (termCell b) root e) :
    NodeBelow (termCell a) root e ∧ ∃ x, termCell a e.val = some x := by
  suffices NodeBelow (termCell a) root e ∧ ∃ r, RawTermDenotes (termCell a) e r by
    obtain ⟨path, _, denotes⟩ := this
    exact ⟨path, rawTermDenotes_cell denotes⟩
  induction below with
  | root => exact ⟨.root, _, decoded⟩
  | child _ cell child ih =>
    obtain ⟨path, _, parent⟩ := ih
    obtain ⟨x, old⟩ := rawTermDenotes_cell parent
    have eq := Option.some.inj ((growth.cells _ _ old).symm.trans cell)
    subst x
    exact ⟨.child path old child, decode_child parent old child⟩


/-- Literal admission across a step that grows the store, keeps the marks and the string flag, and keeps every
spelling. -/
theorem LiteralAdmission.grow_cells {a b : parse.Input} (hok : StoreOK a.t.u.levels a.t.scope) (hdc : DepClosed a)
    (hlit : LiteralAdmission a) (hx : TermArenasExtend a.t.scope b.t.scope)
    (hmark : ∀ u, DepMarked b u → DepMarked a u) (hflag : b.string_package = a.string_package)
    (hsp : ∀ nm ∈ strLitNames, Spelled a.env nm → Spelled b.env nm) : LiteralAdmission b := by
  refine ⟨fun hf nm mem => hsp nm mem (hlit.cached (hflag ▸ hf) nm mem), fun u nm hm hl => ?_⟩
  have hma := hmark u hm
  obtain ⟨y, hy⟩ := hdc.present hma
  obtain ⟨raw, hraw⟩ := hok.terms.decodes u (termCell_some_lt hok.terms.store.packed hy)
  obtain ⟨e, below, needs⟩ := hl
  obtain ⟨below', x, hx'⟩ := nodeBelow_back hx hraw below
  have hcell : ∀ z, termCell b.t.scope e.val = some z → termCell a.t.scope e.val = some z :=
    fun z hz => by rw [hx' , Option.some.inj ((hx.cells _ _ hx').symm.trans hz)]
  have needs' : ((∃ k, termCell a.t.scope e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
      ((∃ s, termCell a.t.scope e.val = some (.Str s)) ∧ nm ∈ strLitNames) := by
    rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
    · exact .inl ⟨⟨k, hcell _ cell⟩, mem⟩
    · exact .inr ⟨⟨s, hcell _ cell⟩, mem⟩
  have hnm : nm ∈ strLitNames := by
    rcases needs with ⟨-, mem⟩ | ⟨-, mem⟩
    · exact natLit_strLit _ mem
    · exact mem
  exact hsp nm hnm (hlit.memo u nm hma ⟨e, below', needs'⟩)

end Layered.Check

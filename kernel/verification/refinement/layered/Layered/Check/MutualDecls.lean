import Layered.Check.BlockDecls
import SessionTheory.ListLemmas
import Layered.Check.Bind
import Layered.Check.MetaStore

/-!
# Closed Declarations across a Mutual Block

`mutual_definition_block` builds the members of an unsafe or partial block, and `mutual_definitions` walks each
member's type structurally and its value with the block's names in scope before inserting every member. The walks
read the input's store and environment, so a member's constants are declared or members of the block and its literals
have their support spelled; with every member inserted, the declarations stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- What the walks of `mutual_definitions` establish of a member: its type names declared constants, its value
declared constants or names in scope, and the literals of both have their support spelled. -/
def MemberRoots (inp : parse.Input) (scope : List (U32 × Usize)) (q : env.Decl × U32) : Prop :=
  (∀ n, ConstReach (termCell inp.t.scope) q.1.ty n → Declared inp n) ∧
  (∀ n, ConstReach (termCell inp.t.scope) q.2 n → Declared inp n ∨ ∃ p ∈ scope, p.1 = n) ∧
  (∀ nm, LiteralAt (termCell inp.t.scope) q.1.ty nm → Spelled inp.env nm) ∧
  (∀ nm, LiteralAt (termCell inp.t.scope) q.2 nm → Spelled inp.env nm)

/-- The insertions of `mutual_definitions` keep the string-package flag. -/
theorem mutual_insert_loop_flag (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok res →
      (litOut res).string_package = self.string_package := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self res h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some p =>
    obtain ⟨d, x⟩ := p
    obtain ⟨⟨r, self1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨hf, -⟩ := insert_decl_frame hins
    cases r with
    | Ok _ =>
      obtain ⟨i, -, h⟩ := bind_eq_ok h
      exact (ih _ _ _ h).trans (by rw [hf])
    | Err _ =>
      cases Result.ok_injective h
      simp only [litOut]
      rw [hf]

/-- The checking loop of `mutual_definitions` (`parse.rs:1291-1305`): every member's walks read the input's store and
environment, which the loop keeps up to the captured context and the string-package flag, whose support it spells. -/
theorem mutual_roots_loop {inp : parse.Input} (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (decls : alloc.vec.Vec (env.Decl × U32)) (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
    (hfl : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok res →
      SPCapture self inp → (self.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm) →
      (∀ p ∈ sliceRest iter, p ∈ decls.val) →
      ∀ inp', (res = .inr inp' ∨ res = .inl (.Ok (), inp')) →
      (∀ q ∈ sliceRest iter, MemberRoots inp scope.val q) ∧
      ∃ selfE : parse.Input, SPCapture selfE inp ∧
        (selfE.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm) ∧
        ∃ iter2, alloc.vec.IntoIteratorVec.into_iter decls = Result.ok iter2 ∧
          parse.Input.mutual_definitions_loop0_loop0 iter2 selfE names scope = Result.ok (.inl inp') := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res h hsc hsp hsub inp' hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨ho, hrest⟩ := slice_next_rest hn
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases hsl : sliceRest iter with
  | nil =>
    rw [hsl, List.head?_nil] at ho
    subst ho
    obtain ⟨iter2, hi2, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inr p =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (mutual_insert_loop_err names scope _ _ _ hs1 inp')
    | inl self1 =>
      cases Result.ok_injective hs
      simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
        exact ⟨fun q hq => (by cases hq), self, hsc, hsp, iter2, hi2, hs1⟩
      · cases hres
  | cons p rest =>
    rw [hsl, List.head?_cons] at ho
    subst ho
    obtain ⟨d, value⟩ := p
    have hpd : (d, value) ∈ decls.val := hsub _ (by rw [hsl]; exact .head _)
    have key : ∀ x, s = .inr (.inl x) → ∃ (self1 self2 : parse.Input)
        (t' : term.Terms) (ps ps' : Slice U32) (sc0 sc1 : Slice (U32 × Usize)) (rej rej' : Bool),
        x = ({ self2 with t := t' }, decls, names, scope, iter1) ∧
        parse.Input.check_uninterpreted_expr self d.ty ps sc0 rej = Result.ok (.Ok (), self1) ∧
        parse.Input.check_uninterpreted_expr self1 value ps' sc1 rej' = Result.ok (.Ok (), self2) ∧
        builtins.validate self2.t self2.env self2.context d = Result.ok (.Ok (), t') ∧
        sc0.val = ([]) ∧ sc1.val = scope.val := by
      intro x hx
      subst hx
      simp only [lift, alloc.sync.Arc.deref, parse.views.Input.context, alloc.sync.Arc.clone, bind_ok] at hs
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs
           exact ⟨_, _, _, _, _, _, _, _, _, rfl, call_of_map_err ‹_› ‹_›, call_of_map_err ‹_› ‹_›, ‹_›,
             by simp [Array.to_slice, Std.Array.empty], by rw [vec_deref_val]⟩)
        | cases Result.ok_injective hs
    have hnot : ∀ y, s ≠ .inr (.inr y) := by
      intro y hy
      subst hy
      unwind hs
      all_goals cases Result.ok_injective hs
    have hinl : ∀ q, s = .inl q → q.1 ≠ .Ok () := by
      intro q hq
      subst hq
      unwind hs
      all_goals first
        | (cases Result.ok_injective hs; exact err_ne_ok)
        | cases Result.ok_injective hs
    rcases s with q | x | y
    · simp only at h
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (hinl _ rfl)
    · obtain ⟨self1, self2, t', ps, ps', sc0, sc1, rej, rej', rfl, hu1, hu2, hv, hsc0, hsc1⟩ :=
        key _ rfl
      simp only at h
      have hsc' := hsc
      obtain ⟨sp0, cx0, gen0, hself⟩ := hsc'
      have he : self.env = inp.env := by rw [hself]
      have ht : self.t = inp.t := by rw [hself]
      have hvw : self.views = inp.views := by rw [hself]
      have hntS : NameTablesOK self.env := he ▸ hnt
      have hwfS : TermStoreWF self.t.scope := ht ▸ hwf
      obtain ⟨⟨sp1, rfl⟩, hc1, hr1, hl1⟩ := uninterp_ok hntS hwfS (fun h' nm m => he ▸ hsp h' nm m) hu1
      obtain ⟨⟨sp2, rfl⟩, hc2, hr2, hl2⟩ := uninterp_ok (self := { self with string_package := sp1 }) hntS hwfS hc1 hu2
      have ht' := validate_flagged_terms (hfl _ hpd) hv
      subst ht'
      obtain ⟨hroots, selfE, hscE, hspE, iter2, hi2, hl2'⟩ := ih _ _ _ h
        ((SPCapture.of_sp (b := self) ⟨sp2, rfl⟩).trans hsc) (fun h' nm m => he ▸ (hc2 h' nm m : Spelled self.env nm))
        (fun q hq => hsub q (by rw [hsl]; rw [hrest, hsl] at hq; exact .tail _ hq)) inp' hres
      refine ⟨fun q hq => ?_, selfE, hscE, hspE, iter2, hi2, hl2'⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨fun n hn => ?_, fun n hn => ?_, fun nm hl => ?_, fun nm hl => ?_⟩
        · have hn' : ConstReach (termCell self.t.scope) d.ty n := ht ▸ hn
          rcases hr1 n hn' with hd | ⟨p, hp, -⟩
          · exact (declared_congr hvw he).mp hd
          · rw [hsc0] at hp
            cases hp
        · have hn' : ConstReach (termCell self.t.scope) value n := ht ▸ hn
          rcases hr2 n hn' with hd | ⟨p, hp, hpn⟩
          · exact .inl ((declared_congr hvw he).mp hd)
          · rw [hsc1] at hp
            exact .inr ⟨p, hp, hpn⟩
        · have hl' : LiteralAt (termCell self.t.scope) d.ty nm := ht ▸ hl
          exact he ▸ hl1 nm hl'
        · have hl' : LiteralAt (termCell self.t.scope) value nm := ht ▸ hl
          exact he ▸ (hl2 nm hl' : Spelled self.env nm)
      · exact hroots q (by rw [hrest, hsl]; exact hq)
    · exact absurd rfl (hnot y)

/-- `Input::mutual_definitions` (`parse.rs:1284-1309`) on unsafe or partial members: every member's walks read the
input, with the members' names in scope for its value, and the string-package flag it leaves has its support spelled.
-/
theorem mutual_definitions_roots {inp out : parse.Input} {decls : alloc.vec.Vec (env.Decl × U32)}
    (hnt : NameTablesOK inp.env) (hwf : TermStoreWF inp.t.scope)
    (hsp : inp.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm)
    (hfl : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (h : parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), out)) :
    (∀ q ∈ decls.val, MemberRoots inp (decls.val.map fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) q) ∧
      (out.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm) := by
  unfold parse.Input.mutual_definitions at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨names, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨e, -, h⟩ := bind_eq_ok h
    exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm1
  cases Result.ok_injective hm1
  obtain ⟨scope, hscope, h⟩ := bind_eq_ok h
  have hsv : scope.val = decls.val.map (fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) := by
    have := collect_map_slice (g := fun q : env.Decl × U32 => (q.1.name, alloc.vec.Vec.len q.1.params))
      (fun _ x => ⟨(), rfl⟩) hscope
    simpa [sliceRest, vec_deref_val] using this
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  have hsr : sliceRest iter = decls.val := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hiter
    cases Result.ok_injective hiter
    simp only [sliceRest, List.drop_zero]
    rfl
  have hres : s3 = .inr out ∨ s3 = .inl (.Ok (), out) := by
    rcases s3 with p | self1
    · simp only at h
      cases Result.ok_injective h
      exact .inr rfl
    · simp only at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl rfl
  obtain ⟨hroots, selfE, -, hspE, iter2, -, hl2⟩ := mutual_roots_loop hnt hwf decls names scope hfl inp iter s3 hs3
    (SPCapture.refl _) hsp (fun q hq => by rw [hsr] at hq; exact hq) out hres
  have hfo : out.string_package = selfE.string_package := mutual_insert_loop_flag names scope _ _ _ hl2
  refine ⟨fun q hq => ?_, fun h' => hspE (hfo ▸ h')⟩
  rw [← hsv]
  exact hroots q (by rw [hsr]; exact hq)

/-- `Input::mutual_definition_block` (`declaration.rs:310-338`) builds the block's members from its records, as
unsafe or partial definitions of their values, and hands them to `mutual_definitions`. -/
theorem mutual_definition_block_calls {inp out : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), out)) :
    ∃ (u p : Bool) (decls : alloc.vec.Vec (env.Decl × U32)),
      ((sf = .Unsafe ∧ u = true ∧ p = false) ∨ (sf = .Partial ∧ u = false ∧ p = true)) ∧
      List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
      parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), out) := by
  have fin : ∀ (u p : Bool) (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) res,
      alloc.vec.IntoIteratorVec.into_iter defs = Result.ok iter →
      declaration.Input.mutual_definition_block_loop iter inp sf u p
        (alloc.vec.Vec.with_capacity (env.Decl × U32) (alloc.vec.Vec.len defs)) = Result.ok res →
      res = .inl (.Ok (), out) →
      ∃ decls : alloc.vec.Vec (env.Decl × U32), List.Forall₂ (FromDef inp.env u p) defs.val decls.val ∧
        parse.Input.mutual_definitions inp decls = Result.ok (.Ok (), out) := by
    intro u p iter res hii hl hres
    have hiv : iter.val = defs.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hii
      cases Result.ok_injective hii
      rfl
    obtain ⟨ds', new, heq, hf, hmd⟩ := mutual_block_loop_ok _ _ _ _ _ _ _ hl out hres
    have hnew : ds'.val = new := by simpa [alloc.vec.Vec.with_capacity] using heq
    rw [hiv, ← hnew] at hf
    exact ⟨ds', hf, hmd⟩
  unfold declaration.Input.mutual_definition_block at h
  unwind h
  all_goals first
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1 err_ne_ok
    | exact absurd (Prod.mk.inj (Result.ok_injective h)).1
        (mutual_block_loop_err _ _ _ _ _ _ _ (by assumption) _ rfl)
    | (obtain ⟨decls, hg, hmd⟩ := fin _ _ _ _ (by assumption) (by assumption) (by cases Result.ok_injective h; rfl)
       exact ⟨_, _, decls, .inl ⟨rfl, rfl, rfl⟩, hg, hmd⟩)
    | (obtain ⟨decls, hg, hmd⟩ := fin _ _ _ _ (by assumption) (by assumption) (by cases Result.ok_injective h; rfl)
       exact ⟨_, _, decls, .inr ⟨rfl, rfl, rfl⟩, hg, hmd⟩)

/-- Every key of the updates has a row after them. -/
theorem foldl_update_member {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (R : U32 → Option env.Decl) (x : α), x ∈ xs →
      ∃ d, xs.foldl (fun (r : U32 → Option env.Decl) (y : α) => Function.update r (key y) (some (val y))) R (key x) =
        some d
  | [], _, _, h => nomatch h
  | y :: ys, R, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_update_isSome key val ys ⟨val x, Function.update_self _ _ _⟩
    · exact foldl_update_member key val ys _ x h

/-- A spelling stays when the name tables stay and the earlier rows stay. -/
theorem Spelled.of_rows {ev0 ev : env.Environment} {rows R : U32 → Option env.Decl} {nm : Lean.Name}
    (h0 : EnvRows ev0 rows) (h : EnvRows ev R) (hkeep : ∀ n d, rows n = some d → R n = some d)
    (hmap : ev.name_map = ev0.name_map) (hkeys : ev.name_keys = ev0.name_keys) (sp : Spelled ev0 nm) :
    Spelled ev nm := by
  obtain ⟨n, d, hg, hk, hl⟩ := sp
  refine ⟨n, d, ?_, by rw [hkeys]; exact hk, ?_⟩
  · unfold nameGet at hg ⊢
    rw [hmap]
    exact hg
  · rw [h.map, hkeep n d (Result.ok_injective ((h0.map n).symm.trans hl))]

/-- An unsafe or partial mutual block (`declaration.rs:310-338`) keeps the declarations closed and the literal
support admitted: every member's type names declared constants, its value declared constants or members of the
block, its literals have their support spelled, and every member is inserted. -/
theorem mutual_definition_block_facts {inp out : parse.Input} {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hlit : LiteralAdmission inp)
    (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ LiteralAdmission out := by
  obtain ⟨u, p, decls, hflags, hf, hmd⟩ := mutual_definition_block_calls h
  have hmem : ∀ q ∈ decls.val, ∃ m ∈ defs.val, FromDef inp.env u p m q := fun q hq => List.Forall₂.mem_right hf q hq
  have hfl : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true := by
    intro q hq
    obtain ⟨m, -, -, -, -, -, hu, hp, -⟩ := hmem q hq
    rcases hflags with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩
    · exact .inl hu
    · exact .inr hp
  obtain ⟨hroots, hspOut⟩ := mutual_definitions_roots hnt hok.terms.store hlit.cached hfl hmd
  obtain ⟨selfE, ⟨sp, cx, gen, hselfE⟩, hout, hE2, -, -, hmap, hkeys, -, hold⟩ :=
    mutual_definitions_ok hok henv (fun q hq => by
      obtain ⟨m, -, -, -, -, hk, -, -, hv, hlt⟩ := hmem q hq
      exact ⟨⟨m.hints, by rw [hk, hv]⟩, hlt⟩) hmd
  subst hselfE
  have ht : out.t = inp.t := by rw [hout]
  have hdeps : out.recording_deps = inp.recording_deps ∧ out.stream_memo = inp.stream_memo ∧
      out.dependencies = inp.dependencies := by rw [hout]; exact ⟨rfl, rfl, rfl⟩
  let R := decls.val.foldl (fun (r : U32 → Option env.Decl) (q : env.Decl × U32) => Function.update r q.1.name (some q.1)) rows
  have spell : ∀ nm, Spelled inp.env nm → Spelled out.env nm := fun nm sp =>
    Spelled.of_rows henv.table hE2.table hold hmap hkeys sp
  have declaredR : ∀ n, Declared inp n → ∃ x, R n = some x := fun n hn => by
    obtain ⟨x, hx⟩ := declared_rows henv.table hn
    exact ⟨x, hold n x hx⟩
  have memberR : ∀ q ∈ decls.val, ∃ x, R q.1.name = some x := fun q hq =>
    foldl_update_member (fun q : env.Decl × U32 => q.1.name) (fun q => q.1) decls.val rows q hq
  refine ⟨?_, ?_⟩
  · rw [ht]
    refine DeclsClosed.of_rows hdc henv (TermArenasExtend.refl _) hE2.table hold (fun nm _ sp => spell nm sp)
      (fun n d hR hrn => ?_)
    rcases foldl_update_mem_or (fun q : env.Decl × U32 => q.1.name) (fun q => q.1) decls.val rows n d hR with
      ⟨q, hq, hqn, rfl⟩ | ⟨hr, -⟩
    · obtain ⟨m, -, -, -, -, hk, -, -, hv, -⟩ := hmem q hq
      obtain ⟨hty, hval, hlty, hlval⟩ := hroots q hq
      refine ⟨fun _ => by simp [plainKind, hk], by simp [declMeta, hk], fun root mem => ?_⟩
      simp only [declRoots, hk, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨fun c hc => declaredR c (hty c hc), fun nm hl => spell nm (hlty nm hl)⟩
      · refine ⟨fun c hc => ?_, fun nm hl => spell nm (hlval nm (by rw [← hv] at hl; exact hl))⟩
        rcases hval c (by rw [← hv] at hc; exact hc) with hd | ⟨p', hp', hpc⟩
        · exact declaredR c hd
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hp'
          rw [← hpc]
          exact memberR q' hq'
    · rw [hr] at hrn
      cases hrn
  · refine ⟨fun hf' nm mem => spell nm (hspOut hf' nm mem), fun root nm hm hl => ?_⟩
    have hm' : DepMarked inp root := by
      unfold DepMarked at hm ⊢
      rw [hdeps.1, hdeps.2.1, hdeps.2.2] at hm
      exact hm
    exact spell nm (hlit.memo root nm hm' (by rw [ht] at hl; exact hl))

end Layered.Check


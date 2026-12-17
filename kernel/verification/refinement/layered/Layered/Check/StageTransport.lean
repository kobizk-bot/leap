import Layered.Check.StageLit
import SessionTheory.ListLemmas
import Layered.Check.StageNat
import Layered.Check.LitScoping
import Layered.Check.MetaStore

/-!
# The literal transport of the second stage, from the run

The facts the second stage's literal transport reads, produced from the block's run: the block's families fill no
known constant of the first stage; the reserved `Nat` constructor slots of the second stage are empty while no row
displays a `Nat` constructor name; and a literal kind the gate opens has a support name the entry does not spell.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell lookupDeclInMap termCell)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Layered.Session (bv joinBytes fixed_plain display_denotes denotes_inj denotes_display bv_inj plainNameB
  plainName_of PlainName)
open Leap.EndStatement (fixedSpellings)

namespace Layered.Check

theorem knownTexts_lookup {k : nbe.Known} {i : Nat} {o : Option U32} (hi : (knownOptions k)[i]? = some o) :
    ∃ text, (knownTexts.map toStr)[i]? = some text := by
  have hlt : i < (knownTexts.map toStr).length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa [knownOptions, knownTexts] using this
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

/-- A fresh family cannot fill a known slot of the entry's captured context. -/
theorem families_not_known {rows : U32 → Option env.Decl} {k : nbe.Known}
    (present : ∀ (i : Nat) (m : U32), (knownOptions k)[i]? = some (some m) → (rows m).isSome)
    {names : List U32} (fresh : ∀ m ∈ names, rows m = none) :
    ∀ m ∈ names, ∀ i : Nat, (knownOptions k)[i]? ≠ some (some m) := by
  intro m member i read
  have found := present i m read
  rw [fresh m member] at found
  cases found

/-- The reserved `Nat` constructor slots are empty when no present row displays a `Nat` constructor name. -/
theorem nat_ctor_slots_none {ev : env.Environment} {rows : U32 → Option env.Decl} {k : nbe.Known}
    (hnt : NameTablesOK ev)
    (hslot : ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k)[i]? = some (some m) → nameGet ev text = Result.ok (some m) ∧ (rows m).isSome)
    (hctor : ∀ z : U32, (arenaCell ev.names z.val = some (toStr "Nat.zero") ∨
      arenaCell ev.names z.val = some (toStr "Nat.succ")) → rows z = none) :
    k.nat_zero = none ∧ k.nat_succ = none := by
  have key : ∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k)[i]? = some o → (text = toStr "Nat.zero" ∨ text = toStr "Nat.succ") → o = none := by
    intro i text o ht hi htx
    cases o with
    | none => rfl
    | some m =>
      obtain ⟨hget, hrow⟩ := hslot i text m ht hi
      have hc := hnt.2.2.2.2.2.1 text m hget
      rw [hctor m (by rcases htx with rfl | rfl; exacts [.inl hc, .inr hc])] at hrow
      cases hrow
  exact ⟨key 1 _ _ (by simp [knownTexts]) (by simp [knownOptions]) (.inl rfl),
    key 2 _ _ (by simp [knownTexts]) (by simp [knownOptions]) (.inr rfl)⟩

theorem RawHasLit.mono_gate {g g' : LitGate} (hn : g.nat = true → g'.nat = true)
    (hs : g.str = true → g'.str = true) (r : RawTerm) : RawHasLit g r → RawHasLit g' r := by
  induction r with
  | natLit _ => exact hn
  | strLit _ => exact hs
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact Or.imp ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact Or.imp ih1 (Or.imp ih2 ih3)
  | proj _ _ _ ih => exact ih
  | bound _ | free _ | sort _ | const _ _ => exact id

theorem RawHasLit.off {g : LitGate} (hn : g.nat = false) (hs : g.str = false) (r : RawTerm) :
    ¬ RawHasLit g r := by
  induction r with
  | natLit _ => intro h; change g.nat = true at h; rw [hn] at h; cases h
  | strLit _ => intro h; change g.str = true at h; rw [hs] at h; cases h
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact fun h => h.elim ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact fun h => h.elim ih1 (fun h => h.elim ih2 ih3)
  | proj _ _ _ ih => exact ih
  | bound _ | free _ | sort _ | const _ _ => exact id

/-- Every root of a row decodes. -/
theorem EnvOK.root_decodes {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) {n : U32} {d : env.Decl} (hd : rows n = some d)
    {root : U32} (hroot : root ∈ declRoots d) : ∃ raw, RawTermDenotes (termCell t.scope) root raw := by
  unfold declRoots at hroot
  rcases List.mem_cons.mp hroot with rfl | hr
  · obtain ⟨raw, h, -⟩ := hE.tyClosed n d hd
    exact ⟨raw, h⟩
  · split at hr
    · rename_i v hints hk
      simp only [List.mem_singleton] at hr
      subst hr
      obtain ⟨raw, h, -⟩ := hE.valueClosed n d _ hints hd hk
      exact ⟨raw, h⟩
    · rename_i np ni nm nmin rules k ind hk
      obtain ⟨r, hrm, rfl⟩ := List.mem_map.mp hr
      obtain ⟨raw, h, -⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hrm
      exact ⟨raw, h⟩
    · cases hr

/-- A string schema needs every string slot, so a world missing one has none. -/
theorem no_stringTypeSchema {W : World}
    (h : W.known.nat = none ∨ W.known.string = none ∨ W.known.string_of_list = none ∨ W.known.char_ = none ∨
      W.known.char_of_nat = none ∨ W.known.list = none ∨ W.known.list_nil = none ∨ W.known.list_cons = none) :
    ∀ e', ¬ W.StringTypeSchema e' := fun e' hs => by
  obtain ⟨h0, h3, h4, h5, h6, h7, h8, h9⟩ := stringTypeSchema_slots hs
  rcases h with h | h | h | h | h | h | h | h
  exacts [h0 h, h3 h, h4 h, h5 h, h6 h, h7 h, h8 h, h9 h]

/-- The literal transport of the second stage of a block's run: under the gate of the known constants that
changed between the first two stages, the tables agree outside the gate in both directions, the second stage's
world holds no gated literal, and neither do the constructor types or the first family's parameter types. The
block's families fill no known constant of the first stage. -/
theorem stage2_transport {inp : parse.Input} {rows : U32 → Option env.Decl} {ck1 ck3 : check.Checker}
    {ds : List env.Decl} {inds : List inductive.Ind} {ctors : List inductive.Ctor} {pqs : List (U32 × RawTerm)}
    {names : alloc.vec.Vec U32} {levels : List U32} {np : Nat} {T1 : LocalTable} {Δ1 : Ctx}
    -- the entry
    {entryContext : synthetic.Context} (hEI : EnvOK inp.t inp.env entryContext rows)
    -- an earlier input with the entry's rows whose declarations are closed
    {t0 : term.Terms} {ev0 : env.Environment} {earlierContext : synthetic.Context}
    (hE0 : EnvOK t0 ev0 earlierContext rows)
    (hDC : DeclsClosed t0 ev0) (hx0 : TermArenasExtend t0.scope inp.t.scope)
    -- the run
    (hslot1 : ∀ (i : Nat) (m : U32), (knownOptions ck1.en.known)[i]? = some (some m) → (rows m).isSome)
    (hcls : ∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ ds.map (·.name), o3 = some n ∧ arenaCell inp.env.names n.val = some text))
    (hslot3 : ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions ck3.en.known)[i]? = some (some m) → nameGet ck3.en.env text = Result.ok (some m) ∧
        ((ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          m).isSome)
    (hE3 : EnvOK ck3.en.t ck3.en.env ck3.en.context
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
    (hnt3 : NameTablesOK ck3.en.env) (hmap3 : ck3.en.env.name_map = inp.env.name_map)
    (hnames3 : ck3.en.env.names = inp.env.names)
    (hxN1 : TermArenasExtend inp.t.scope ck1.en.t.scope)
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hfam : ∀ d ∈ ds, ∃ ind ∈ inds, declRoots d = [ind.d.ty])
    (hformer : ∀ ind ∈ inds, ∃ τ, Replays (engineWorld ck1.en) T1 Δ1 (.infer .full CEnv.empty ind.d.ty τ))
    (hcl : ∀ ind ∈ inds, TermClosed inp.t ind.d.ty)
    (hpqs : (∀ ind ∈ inds, RawLit inp.t.scope ind.d.ty) →
      (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp.t.scope root) →
      ∀ q ∈ pqs, ¬ RawHasLit strGate q.2)
    -- the block's checks
    (hfresh : ∀ m ∈ ds.map (·.name), rows m = none)
    (hres : ∀ n ∈ ds.map (·.name), ∀ text, arenaCell inp.env.names n.val = some text → text ∉ reservedCtorTexts)
    (hNat : (∃ n ∈ ds.map (·.name), arenaCell inp.env.names n.val = some (toStr "Nat")) →
      pqs = [] ∧ ∀ z : U32, (arenaCell inp.env.names z.val = some (toStr "Nat.zero") ∨
        arenaCell inp.env.names z.val = some (toStr "Nat.succ")) → rows z = none)
    -- the constructor types as `inductive::uniform` read them, at earlier terms and environment
    {tU : term.Terms} {evU : env.Environment} (hxU : TermArenasExtend tU.scope ck3.en.t.scope)
    (hgetU : ∀ K ∈ knownTexts, nameGet evU (toStr K) = nameGet inp.env (toStr K))
    (hunU : NameMapTotal evU)
    (hU : ∀ c ∈ ctors, ∀ raw, RawTermDenotes (termCell tU.scope) c.d.ty raw →
      Uniform names.val levels np
        (inductive.literal_has_occ evU (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false)
        (inductive.literal_has_occ evU (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false) 0 raw)
    (hctcl : ∀ c ∈ ctors, TermClosed tU c.d.ty) (hnames : ∀ n ∈ ds.map (·.name), n ∈ names.val)
    -- the literal names an opened gate leaves unspelled at the entry
    (hgateU : ((stageGate ck1.en.known ck3.en.known).nat = true → ∃ nm ∈ natLitNames, ¬ Spelled ev0 nm) ∧
      ((stageGate ck1.en.known ck3.en.known).str = true → ∃ nm ∈ strLitNames, ¬ Spelled ev0 nm)) :
    let gL := stageGate ck1.en.known ck3.en.known
    (∀ m ∈ ds.map (·.name), ∀ i : Nat, (knownOptions ck1.en.known)[i]? ≠ some (some m)) ∧
    KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
    LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
    (∀ c ∈ ctors, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) c.d.ty rc → ¬ RawHasLit gL rc) ∧
    (∀ c ∈ ctors, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) c.d.ty rc →
      ∀ nm : alloc.vec.Vec U32, nm.val = names.val →
      (inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref nm) =
          Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref nm) =
          Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc)) ∧
    ∀ q ∈ pqs, ¬ RawHasLit gL q.2 := by
  intro gL
  have hxN := hxN1.trans hxN13
  have hget : ∀ K ∈ knownTexts, nameGet ck3.en.env (toStr K) = nameGet inp.env (toStr K) := fun K _ => by
    unfold nameGet; rw [hmap3]
  have hempty := stageGate_empty hcls
  -- the `Nat` slot changed only for a family displaying `Nat`
  have hNatFam : ck3.en.known.nat ≠ ck1.en.known.nat →
      ∃ n ∈ ds.map (·.name), arenaCell inp.env.names n.val = some (toStr "Nat") := fun hne => by
    rcases hcls 0 (toStr "Nat") ck1.en.known.nat ck3.en.known.nat (by simp [knownTexts]) (by simp [knownOptions]) (by simp [knownOptions]) with
      h | ⟨-, n, hn, -, hc⟩
    · exact absurd h hne
    · exact ⟨n, hn, hc⟩
  have hres' : ∀ n ∈ ds.map (·.name), ∀ text, arenaCell inp.env.names n.val = some text →
      text ∉ reservedCtorTexts := hres
  have hnatCtors : ck3.en.known.nat ≠ ck1.en.known.nat →
      ck3.en.known.nat_zero = none ∧ ck3.en.known.nat_succ = none := fun hne => by
    obtain ⟨-, hz⟩ := hNat (hNatFam hne)
    refine nat_ctor_slots_none hnt3 hslot3 fun z hz' => ?_
    rw [hnames3] at hz'
    have hzn : z ∉ ds.map (·.name) := fun hm => by
      rcases hz' with h | h
      · exact hres z hm _ h (by unfold reservedCtorTexts; exact List.mem_cons_self)
      · exact hres z hm _ h (by unfold reservedCtorTexts; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hfold : List.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
        Function.update r d.name (some d)) rows ds z = rows z :=
      foldl_update_eq_of_forall_ne (·.name) id ds rows z (by
        intro x hx hxz
        exact hzn (List.mem_map.mpr ⟨x, hx, hxz⟩))
    rw [hfold]
    exact hz z hz'
  obtain ⟨hA31, hA13⟩ := stageGate_agrees (names := fun i => arenaCell inp.env.names i) hcls hres' hnatCtors
  -- the first stage's world has no `Nat` for the `Nat` gate and no string schema for the string gate
  have hnat1 : gL.nat = true → (engineWorld ck1.en).known.nat = none := hempty.1
  have hstr1 : gL.str = true → ∀ e', ¬ (engineWorld ck1.en).StringTypeSchema e' := fun h =>
    no_stringTypeSchema (hempty.2 h)
  -- the former types hold no gated literal
  have hformerLit : ∀ {g : LitGate}, (g.nat = true → gL.nat = true) → (g.str = true → gL.str = true) →
      ∀ ind ∈ inds, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) ind.d.ty raw → ¬ RawHasLit g raw := by
    intro g hgn hgs ind hind raw hraw hl
    obtain ⟨τ, hτ⟩ := hformer ind hind
    exact Replays.inferFull_noLit hτ (fun h => hnat1 (hgn h)) (fun h => hstr1 (hgs h))
      (Layered.Nbe.RawTermDenotes.termHasLit hraw hl)
  -- the entry's rows hold no gated literal
  have hrowsLit : ∀ {g : LitGate}, (g.nat = true → gL.nat = true) → (g.str = true → gL.str = true) →
      ∀ n d, rows n = some d → ∀ root ∈ declRoots d, ∀ raw,
        RawTermDenotes (termCell inp.t.scope) root raw → ¬ RawHasLit g raw := by
    intro g hgn hgs n d hd root hroot raw hraw
    obtain ⟨prior, hprior⟩ := hE0.root_decodes hd hroot
    have same := RawTermDenotes.functional hraw (hprior.mono hx0.cells)
    subst raw
    exact rows_lit_of_declsClosed hDC hE0.table (fun h => hgateU.1 (hgn h))
      (fun h => hgateU.2 (hgs h)) n d hd root hroot prior hprior
  have hrows3 : ∀ n d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) rows) n = some d → ∀ root ∈ declRoots d, ∀ raw,
        RawTermDenotes (termCell ck3.en.t.scope) root raw → ¬ RawHasLit gL raw := by
    intro n d hd root hroot raw hraw
    rcases foldl_update_some (·.name) id ds rows hd with hd0 | ⟨x, hx, -, rfl⟩
    · obtain ⟨raw0, hraw0⟩ := hEI.root_decodes hd0 hroot
      rw [RawTermDenotes.functional hraw (hraw0.mono hxN.cells)]
      exact hrowsLit id id n d hd0 root hroot raw0 hraw0
    · obtain ⟨ind, hind, hroots⟩ := hfam d hx
      rw [hroots, List.mem_singleton] at hroot
      subst hroot
      obtain ⟨raw1, hraw1, -⟩ := hcl ind hind
      have hr1 := hraw1.mono hxN1.cells
      rw [RawTermDenotes.functional hraw (hr1.mono hxN13.cells)]
      exact hformerLit id id ind hind raw1 hr1
  -- the constructor types
  have htexts : ∀ K ∈ knownTexts, nameGet ck3.en.env (toStr K) = nameGet evU (toStr K) :=
    fun K hK => (hget K hK).trans (hgetU K hK).symm
  have hlitOcc := stageGate_literal (names := alloc.vec.Vec.deref names) hcls
    (fun i text m ht hi => (hslot3 i text m ht hi).1) htexts hunU
    (fun n hn => by rw [vec_deref_val]; exact hnames n hn)
  refine ⟨families_not_known hslot1 hfresh, hA31, hA13,
    litWorld_engine_of_rows hE3 hrows3,
    fun c hc => uniform_gate_noLit (hU c hc) (hctcl c hc) hxU hlitOcc.1 hlitOcc.2,
    fun c hc => uniform_lit_raw (hU c hc) (hctcl c hc) hxU htexts, fun q hq => ?_⟩
  -- the first family's parameter types
  cases hgn : gL.nat
  · cases hgs : gL.str
    · exact RawHasLit.off hgn hgs _
    · intro hl
      refine hpqs (fun ind hind => ?_) (fun n d hd root hroot => ?_) q hq
        (RawHasLit.mono_gate (fun h => by rw [hgn] at h; cases h) (fun _ => rfl) _ hl)
      · obtain ⟨raw, hraw, -⟩ := hcl ind hind
        exact ⟨raw, hraw, hformerLit (g := strGate) (fun h => by cases h) (fun _ => hgs) ind hind raw
          (hraw.mono hxN1.cells)⟩
      · obtain ⟨raw, hraw⟩ := hEI.root_decodes hd hroot
        exact ⟨raw, hraw, hrowsLit (g := strGate) (fun h => by cases h) (fun _ => hgs) n d hd root hroot raw hraw⟩
  · have hne : ck3.en.known.nat ≠ ck1.en.known.nat := by
      simpa [gL, stageGate] using hgn
    rw [(hNat (hNatFam hne)).1] at hq
    cases hq

/-- Two cells displaying the same fixed spelling are the same name. -/
theorem fixed_display_unique {ev : env.Environment} (hnt : NameTablesOK ev) {sp : Lean.Name}
    (hsp : sp ∈ fixedSpellings) {text : Str} (hb : bv text = joinBytes sp) {z z' : U32}
    (hz : arenaCell ev.names z.val = some text) (hz' : arenaCell ev.names z'.val = some text) : z = z' := by
  obtain ⟨hpl, hne⟩ := fixed_plain sp hsp
  exact denotes_inj hnt (display_denotes hnt hpl hne hz hb) (display_denotes hnt hpl hne hz' hb)

/-- The validated rows of a block's families: no family displays a reserved constructor name, and a family
displaying `Nat` has no parameters and constructors displaying `Nat.zero` and `Nat.succ`. -/
theorem block_families_validated {inds : List inductive.Ind} {ils : List U32} {dsMeta : List env.Decl}
    {base : U32 → Option env.Decl} {ev : env.Environment} {recursive reflexive : Bool} {res : U32}
    (hMeta : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.zip ils) dsMeta)
    (hils : ils.length = inds.length)
    (hval : ∀ n ∈ inds.map (·.d.name), ∃ d,
      dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) base n =
        some d ∧ ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    (∀ n ∈ inds.map (·.d.name), ∀ text, arenaCell ev.names n.val = some text → text ∉ reservedCtorTexts) ∧
    (∀ n ∈ inds.map (·.d.name), arenaCell ev.names n.val = some (toStr "Nat") →
      ∃ ind ∈ inds, ind.params = 0#usize ∧ ∃ z s, ind.ctors.val = [z, s] ∧
        arenaCell ev.names z.val = some (toStr "Nat.zero") ∧ arenaCell ev.names s.val = some (toStr "Nat.succ")) := by
  -- the row of each family is its metadata row
  have hrow : ∀ n ∈ inds.map (·.d.name), ∃ ik ∈ inds.zip ils, ∃ ident d, ik.1.d.name = n ∧
      d = { ik.1.d with
        kind := (env.Kind.Inductive ik.1.params ik.1.indices ik.1.ctors recursive reflexive 0#usize ik.1.all res ik.2),
        identity := some ident } ∧
      ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t ev ctx d = Result.ok (.Ok (), t') := by
    intro n hn
    obtain ⟨d, hd, t, t', ctx, hv⟩ := hval n hn
    obtain ⟨ind, hind, rfl⟩ := List.mem_map.mp hn
    rcases foldl_update_mem_or (·.name) (fun x => x) dsMeta base _ d hd with ⟨x, hx, hxn, rfl⟩ | ⟨-, hne⟩
    · obtain ⟨ik, hik, ident, rfl⟩ := List.Forall₂.mem_right hMeta _ hx
      exact ⟨ik, hik, ident, _, hxn, rfl, t, t', ctx, hv⟩
    · exfalso
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hind
      have hj' : j < ils.length := by rw [hils]; exact hj
      have hmem : (inds[j], ils[j]) ∈ inds.zip ils := by
        have := List.getElem_mem (l := inds.zip ils) (n := j) (by simp only [List.length_zip]; omega)
        simpa using this
      obtain ⟨y, hy, ident, rfl⟩ := List.Forall₂.mem_left hMeta hmem
      exact hne _ hy rfl
  refine ⟨fun n hn text htx => ?_, fun n hn htx => ?_⟩
  · obtain ⟨ik, -, ident, d, hikn, rfl, t, t', ctx, hv⟩ := hrow n hn
    refine family_text_not_ctor (d := { ik.1.d with
        kind := (env.Kind.Inductive ik.1.params ik.1.indices ik.1.ctors recursive reflexive 0#usize ik.1.all res ik.2),
        identity := some ident })
      (Layered.Terms.arena_index_of_cell (by rw [Layered.Terms.cast_usize_val]; simp only; rw [hikn]; exact htx)) hv
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · obtain ⟨ik, hik, ident, d, hikn, rfl, t, t', ctx, hv⟩ := hrow n hn
    obtain ⟨cs, r1, r2, r3, all, r4, r5, hk, z, s, hzs, hz, hs⟩ :=
      nat_family_shape (Layered.Terms.arena_index_of_cell (by rw [Layered.Terms.cast_usize_val]; simp only; rw [hikn]; exact htx)) hv
    simp only [env.Kind.Inductive.injEq] at hk
    obtain ⟨hp, -, hc, -⟩ := hk
    refine ⟨ik.1, (List.of_mem_zip hik).1, hp, z, s, ?_, ?_, ?_⟩
    · rw [hc]
      simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using hzs
    · have hc := Leap.EndStatement.arenaCell_of_index (α := alloc.sync.Arc Str) hz
      simpa only [Layered.Terms.cast_usize_val] using hc
    · have hc := Leap.EndStatement.arenaCell_of_index (α := alloc.sync.Arc Str) hs
      simpa only [Layered.Terms.cast_usize_val] using hc

theorem ascii_of {s : String} (h : s.toList.all (fun c => decide (c.toNat < 128)) = true) :
    ∀ c ∈ s.toList, c.toNat < 128 := fun c hc => by
  simpa using List.all_eq_true.mp h c hc

theorem bv_lit {s : String} {nm : Lean.Name} (hl : s.length ≤ 1000) (ha : ∀ c ∈ s.toList, c.toNat < 128)
    (hj : joinBytes nm = s.toList.map Char.toNat) : bv (toStr s) = joinBytes nm := by
  rw [bv, toStr_ascii (lit_fits _ hl) ha, hj]

/-- A spelled plain name is found under any text with its joined bytes, and has a declaration. -/
theorem Spelled.nameGet_text {ev : env.Environment} (hnt : NameTablesOK ev) {nm : Lean.Name} (hpl : PlainName nm)
    (hne : nm ≠ .anonymous) {text : Str} (hb : bv text = joinBytes nm) (h : Spelled ev nm) :
    ∃ n d, nameGet ev text = Result.ok (some n) ∧ lookupDeclInMap ev.decls n = Result.ok (some d) := by
  obtain ⟨n, d, hget, hden, hd⟩ := h
  have hc := hnt.2.2.2.2.2.1 _ n hget
  obtain ⟨q, hq, hbq⟩ := denotes_display hnt hden hpl hne
  rw [hc] at hq
  have htext : text = toStr (nm.toStringWithSep "." false) := bv_inj (hb.trans (by rw [Option.some.inj hq]; exact hbq.symm))
  subst htext
  exact ⟨n, d, hget, hd⟩

/-- A changed known slot names a fresh row at its raw key. In an earlier
environment with the entry rows, that same raw key has no declaration. -/
theorem gate_unspelled {rows : U32 → Option env.Decl} {earlier later : env.Environment}
    {k1 k3 : nbe.Known} {added : List U32} {names : Nat → Option Str}
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text))
    (slot3 : ∀ (i : Nat) text m, (knownTexts.map toStr)[i]? = some text →
      (knownOptions k3)[i]? = some (some m) → nameGet later text = Result.ok (some m))
    (fresh : ∀ n ∈ added, rows n = none)
    (earlierRows : EnvRows earlier rows) (earlierNames : NameTablesOK earlier)
    (sameLookup : ∀ s ∈ knownTexts, nameGet earlier (toStr s) = nameGet later (toStr s)) :
    ((stageGate k1 k3).nat = true → ∃ nm ∈ natLitNames, ¬ Spelled earlier nm) ∧
    ((stageGate k1 k3).str = true → ∃ nm ∈ strLitNames, ¬ Spelled earlier nm) := by
  have unspelled (i : Nat) (s : String) (nm : Lean.Name)
      (plain : plainNameB nm = true) (len : s.length ≤ 1000)
      (ascii : ∀ c ∈ s.toList, c.toNat < 128) (bytes : joinBytes nm = s.toList.map Char.toNat)
      (named : knownTexts[i]? = some s) {o1 o3 : Option U32}
      (read1 : (knownOptions k1)[i]? = some o1) (read3 : (knownOptions k3)[i]? = some o3)
      (changed : o3 ≠ o1) : ¬ Spelled earlier nm := by
    intro spelled
    have textAt : (knownTexts.map toStr)[i]? = some (toStr s) := by simp [named]
    rcases hcls i (toStr s) o1 o3 textAt read1 read3 with same | ⟨_, n, addedAt, rfl, _⟩
    · exact changed same
    · have lookup := slot3 i (toStr s) n textAt read3
      obtain ⟨plainName, nonempty⟩ := plainName_of plain
      obtain ⟨key, row, earlierLookup, earlierRow⟩ :=
        Spelled.nameGet_text earlierNames plainName nonempty (bv_lit len ascii bytes) spelled
      have keyAt := Option.some.inj (Result.ok_injective
        (earlierLookup.symm.trans ((sameLookup s (List.mem_of_getElem? named)).trans lookup)))
      subst key
      have rowAt := earlierRows.map n
      rw [earlierRow, fresh n addedAt] at rowAt
      cases Result.ok_injective rowAt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [stageGate, decide_eq_true_eq] at h
    exact ⟨`Nat, by simp [natLitNames],
      unspelled 0 "Nat" `Nat rfl (by decide) (ascii_of (by decide)) (by decide) rfl
        (by simp [knownOptions]) (by simp [knownOptions]) h⟩
  · simp only [stageGate, decide_eq_true_eq] at h
    rcases h with h | h | h | h | h | h | h | h
    · exact ⟨`Nat, by simp [strLitNames, natLitNames],
        unspelled 0 "Nat" `Nat rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`String, by simp [strLitNames],
        unspelled 3 "String" `String rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`String.ofList, by simp [strLitNames],
        unspelled 4 "String.ofList" `String.ofList rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`Char, by simp [strLitNames],
        unspelled 5 "Char" `Char rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`Char.ofNat, by simp [strLitNames],
        unspelled 6 "Char.ofNat" `Char.ofNat rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`List, by simp [strLitNames],
        unspelled 7 "List" `List rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`List.nil, by simp [strLitNames],
        unspelled 8 "List.nil" `List.nil rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩
    · exact ⟨`List.cons, by simp [strLitNames],
        unspelled 9 "List.cons" `List.cons rfl (by decide) (ascii_of (by decide)) (by decide) rfl
          (by simp [knownOptions]) (by simp [knownOptions]) h⟩

end Layered.Check

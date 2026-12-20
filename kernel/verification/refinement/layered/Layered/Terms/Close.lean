import Layered.Terms.CellNames

/-!
# Abstracting a Free Variable (`verified_scope_engine::close_atom`, `Terms::abstract_free`)

On a store satisfying `StoreOK`, `close_atom e target d` with `target` the cell of free variable
`v` returns a handle decoding to `raw.close v d`, keeping the invariant.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

theorem RawTerm.close_of_freeBound_le {v : U32} :
    ∀ {t : RawTerm} (d : Nat), t.freeBound ≤ v.val → t.close v d = t
  | .free w, _, h => by
    simp only [RawTerm.freeBound] at h
    have : w ≠ v := fun hw => by subst hw; omega
    simp [RawTerm.close, this]
  | .app f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le d (by omega : a.freeBound ≤ v.val)]
  | .lam f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .pi f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .letE f x a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le d (by omega : x.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .proj n i s, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d h]
  | .bound _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl

private theorem free_cell_packed {s : scope_backend.Storage} {e : Nat} {var : U32}
    (h : termCell s e = some (.Free var)) :
    ∃ p, arenaCell s.packed e = some p ∧ p.kind = .Free ∧ p.a = var := by
  rw [termCell_eq] at h
  cases hp : arenaCell s.packed e with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp, Option.bind_some] at h
    refine ⟨p, rfl, ?_⟩
    unfold packedTerm at h
    cases hk : p.kind <;> simp only [hk] at h
    case Free => cases h; exact ⟨rfl, rfl⟩
    all_goals simp [Option.bind_eq_some_iff] at h

private theorem packedKind_self {k : scope_backend.PackedKind} {b : Bool}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k = ok b) : b = true := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  simpa using (Result.ok_injective h).symm

/-- `may_contain_atom` answers `false` only when the packed free bound of `e` shows the variable of
`target` does not occur, so closing over it changes nothing. -/
theorem may_contain_false {s : scope_backend.Storage} {e target v : U32} (hok : StoreOK L s)
    (ht : termCell s target.val = some (.Free v))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom s e target =
      ok false) (d : Nat) :
    ∀ raw, RawTermDenotes (termCell s) e raw → raw.close v d = raw := by
  intro raw hraw
  obtain ⟨pt, hpt, hkt, hat⟩ := free_cell_packed ht
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq : o = arenaCell s.packed (UScalar.cast .Usize target).val :=
    Result.ok_injective (ho.symm.trans (hok.terms.store.packed.try_packed_uncached_eq _))
  rw [cast_usize_val, hpt] at hoEq
  subst hoEq
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [hkt] at hb
  cases packedKind_self hb
  rw [ite_eq_left rfl] at h
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  have hcn := hok.terms.store.packed.arenaCell_of_packed_uncached hpn
  rw [cast_usize_val] at hcn
  have hm := hok.terms.cells e pn raw hcn hraw
  rw [inline_free_eq, bind_ok] at h
  apply RawTerm.close_of_freeBound_le
  rw [← hat]
  by_cases hf : inlineFree pn < scope_backend.FREE_SAT
  · rw [ite_eq_left hf] at h
    have hle : ¬ (core.convert.num.FromU32U8.from (inlineFree pn) > pt.a) := by
      simpa using Result.ok_injective h
    simp only [gt_iff_lt, not_lt] at hle
    have hv : (core.convert.num.FromU32U8.from (inlineFree pn)).val ≤ pt.a.val := hle
    rw [core.convert.num.FromU32U8.from_val_eq, hm.freeInline hf] at hv
    exact hv
  · rw [ite_eq_right hf] at h
    obtain ⟨f, hfs, hfv, -⟩ := hm.freeSat hf
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · cases Result.ok_injective h
    · rw [hfs, bind_ok] at h
      have hle : ¬ (f > pt.a) := by simpa using Result.ok_injective h
      simp only [gt_iff_lt, not_lt] at hle
      have hv : f.val ≤ pt.a.val := hle
      omega

theorem cached_abstract_some {s : scope_backend.Storage} {e target d r v : U32} (hok : StoreOK L s)
    (ht : termCell s target.val = some (.Free v))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_abstract s e target d =
      ok (some r)) :
    ∀ raw, RawTermDenotes (termCell s) e raw →
      RawTermDenotes (termCell s) r (raw.close v d.val) := by
  intro raw hraw
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_abstract at h
  obtain ⟨v', raw', h1, h2, h3⟩ := hok.abstracts e target d r (cache_get_some h)
  rw [ht] at h1
  cases h1
  rw [hraw.functional h2]
  exact h3

theorem save_abstract_ok {s s' : scope_backend.Storage} {e target d r v : U32} {raw : RawTerm}
    (hok : StoreOK L s) (ht : termCell s target.val = some (.Free v))
    (he : RawTermDenotes (termCell s) e raw)
    (hr : RawTermDenotes (termCell s) r (raw.close v d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target d r =
      ok s') : StoreOK L s' ∧ termCell s' = termCell s ∧ TermArenasExtend s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hterms' : TermStoreOK L { s with abstract_cache := c } :=
    hok.terms.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨⟨hterms',
    ⟨hok.freeNames.sound, hok.freeNames.complete⟩, ?_, hok.substs, hok.blocks, hok.values,
    hok.hints.of_arenas_extend hok.terms.store hterms'.store ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩ le_rfl rfl rfl⟩, rfl,
    ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
  intro e' t' d' r' hh
  rcases cache_insert_has hc hh with ⟨rfl, rfl, rfl, rfl⟩ | hold
  · exact ⟨v, raw, ht, he, hr⟩
  · exact hok.abstracts e' t' d' r' hold

/-- `intern` of a non-rigid shape builds the node through `Storage::node`. -/
theorem make_node_levels {sh : scope_store.Shape} {node : expr_ast.Node} {P : U32 → Prop}
    (h : scope_backend.make_node sh = ok (some node)) : NodeLevelsOK P node := by
  unfold scope_backend.make_node at h
  split at h <;> (try split at h) <;> cases Result.ok_injective h <;> trivial

/-- `Storage::node` returning no handle leaves the store alone. -/
theorem storage_node_none {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    (hwf : TermStoreWF s) (h : scope_backend.Storage.node s node leaf uh = ok (none, s')) : s' = s :=
  storage_node_spec hwf h

/-- The packed kinds `Store::shape` reports as rigid. -/
def LeafKind (k : scope_backend.PackedKind) : Prop :=
  k = .Free ∨ k = .«Sort» ∨ k = .Const ∨ k = .Nat ∨ k = .Str

/-- What `Store::shape` reports about the cell of `e`. -/
def ShapeAt (s : scope_backend.Storage) (e : U32) : scope_store.Shape → Prop
  | .Bound i => termCell s e.val = some (.Bound i)
  | .Rigid k => k = e ∧ ∃ p, arenaCell s.packed e.val = some p ∧ LeafKind p.kind
  | .App a b => termCell s e.val = some (.App a b)
  | .Bind k a b => termCell s e.val = some (if k then .Lam a b else .Pi a b)
  | .Let a x b => termCell s e.val = some (.Let a x b)
  | .Proj x y a => termCell s e.val = some (.Proj x y a)

/-- `Store::shape` reads the packed cell of `e`. -/
theorem shape_at {s : scope_backend.Storage} {e : U32} {sh : scope_store.Shape}
    (hpwf : ArenaWF s.packed) (hewf : ArenaWF s.extra)
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape s e = ok sh) :
    (∃ p, arenaCell s.packed e.val = some p) ∧ ShapeAt s e sh := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape
    scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell s.packed e.val = some p := by
    have := hpwf.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  refine ⟨⟨p, hcell⟩, ?_⟩
  cases hk : p.kind <;> simp only [hk, bind_ok] at h
  case Bound | App | Lam | Pi =>
    cases Result.ok_injective h
    simp only [ShapeAt, termCell_eq, hcell, Option.bind_some, packedTerm, hk, ↓reduceIte,
      Bool.false_eq_true]
  case Free | «Sort» | Const | Nat | Str =>
    cases Result.ok_injective h
    exact ⟨rfl, p, hcell, by simp [LeafKind, hk]⟩
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨arr, harr, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨w, hw, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    cases Result.ok_injective h
    unfold scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
      at harr
    simp only [lift, bind_ok] at harr
    have hx := hewf.arenaCell_of_extra_uncached harr
    rw [cast_usize_val] at hx
    have hv' := array_index_usize_getElem? hv
    have hw' := array_index_usize_getElem? hw
    simp only [ShapeAt, termCell_eq, hcell, Option.bind_some, packedTerm, hk, hx, Option.bind_eq_bind]
    simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl]
      at hv' hw'
    simp only [hv', hw', Option.bind_some]

/-- A cell `shape` reports as rigid holds a leaf; abstracting a variable other than its own keeps it. -/
theorem rigid_close {s : scope_backend.Storage} {e v : U32} {p : scope_backend.PackedNode}
    {raw : RawTerm} (d : Nat) (hp : arenaCell s.packed e.val = some p) (hk : LeafKind p.kind)
    (hraw : RawTermDenotes (termCell s) e raw) (hne : termCell s e.val ≠ some (.Free v)) :
    raw.close v d = raw := by
  obtain ⟨n, hn⟩ := rawTermDenotes_cell hraw
  have hr := raw_inv hn hraw
  have hn' := hn
  rw [termCell_eq, hp, Option.bind_some] at hn'
  cases n <;> simp only [RawOfNode] at hr
  all_goals first
    | (exfalso
       rcases hk with hk | hk | hk | hk | hk <;> simp [packedTerm, hk, Option.bind_eq_some_iff] at hn'
       done)
    | (subst hr; rfl)
    | (rename_i w
       subst hr
       have : w ≠ v := fun hw => hne (by rw [hn, hw])
       simp [RawTerm.close, this])

/-- What the rebuild step of `close_atom` establishes for its outcome. -/
@[reducible] def CloseStep (L : verified_arena.Arena level_ast.Univ) (v depth : U32) (store : scope_backend.Storage) (e : U32) :
    _root_.Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) →
      Prop
  | .inr p => StoreOK L p.2 ∧ TermArenasExtend store p.2 ∧
      (∀ N, AllCellNames N store → AllCellNames N p.2) ∧
      ∀ r, p.1 = some r → ∀ raw, RawTermDenotes (termCell store) e raw →
        RawTermDenotes (termCell p.2) r (raw.close v depth.val)
  | .inl p => StoreOK L p.1 ∧ TermArenasExtend store p.1 ∧
      (∀ N, AllCellNames N store → AllCellNames N p.1) ∧
      ∀ raw, RawTermDenotes (termCell store) e raw → ∃ node,
        scope_backend.make_node p.2 = ok (some node) ∧
        RawOfNode (termCell p.1) node (raw.close v depth.val)

theorem close_atom_ok (target v : U32) :
    ∀ (store : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom SI store e target depth = ok out →
      StoreOK L store → termCell store target.val = some (.Free v) →
      StoreOK L out.2 ∧ TermArenasExtend store out.2 ∧
        (∀ N, AllCellNames N store → AllCellNames N out.2) ∧
        ∀ r, out.1 = some r → ∀ raw, RawTermDenotes (termCell store) e raw →
          RawTermDenotes (termCell out.2) r (raw.close v depth.val) := by
  partial_induct verified_scope_engine.close_atom
  intro loop ih store e depth out h hok ht
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    cases Result.ok_injective h
    refine ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun r hr raw hraw => ?_⟩
    cases hr
    rw [may_contain_false hok ht hb depth.val raw hraw]
    exact hraw
  | true =>
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some r0 =>
      cases Result.ok_injective h
      exact ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun r hr raw hraw => by
        cases hr; exact cached_abstract_some hok ht ho raw hraw⟩
    | none =>
      obtain ⟨sh, hsh, h⟩ := bind_eq_ok h
      obtain ⟨⟨pe, hpe⟩, hn⟩ := shape_at hok.terms.store.packed hok.terms.store.extra hsh
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      -- What the rebuild step establishes.
      have key : CloseStep L v depth store e sm := by
        split at hsm
        · -- Bound
          rename_i i
          cases Result.ok_injective hsm
          simp only [ShapeAt] at hn
          refine ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun r hr raw hraw => ?_⟩
          cases hr
          have := raw_inv hn hraw
          simp only [RawOfNode] at this
          subst this
          exact hraw
        · -- Rigid
          rename_i token
          simp only [ShapeAt] at hn
          obtain ⟨htok, p, hp, hrig⟩ := hn
          subst token
          split at hsm
          · rename_i hne
            cases Result.ok_injective hsm
            refine ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun r hr raw hraw => ?_⟩
            cases hr
            rw [rigid_close depth.val hp hrig hraw ?_]
            · exact hraw
            · intro hfree
              have := hok.freeNames.unique hfree ht
              subst this
              simp at hne
          · rename_i heq
            have het : e = target := UScalar.eq_of_val_eq (by simpa using heq)
            subst het
            cases Result.ok_injective hsm
            refine ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun raw hraw => ⟨.Bound depth, rfl, ?_⟩⟩
            have := raw_inv ht hraw
            simp only [RawOfNode] at this
            subst this
            simp [RawOfNode, RawTerm.close]
        · -- App
          rename_i a b
          simp only [ShapeAt] at hn
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          obtain ⟨hst1, hx1, hn1, hr1⟩ := ih _ _ _ _ h1 hok ht
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, hn1, fun r hr => by cases hr⟩
          | some va =>
            obtain ⟨⟨o2, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
            obtain ⟨hst2, hx2, hn2, hr2⟩ := ih _ _ _ _ h2 hst1 (hx1.cells _ _ ht)
            cases o2 with
            | none =>
              cases Result.ok_injective hsm; exact ⟨hst2, hx1.trans hx2, fun N h => hn2 N (hn1 N h), fun r hr => by cases hr⟩
            | some vb =>
              cases Result.ok_injective hsm
              refine ⟨hst2, hx1.trans hx2, fun N h => hn2 N (hn1 N h), fun raw hraw => ⟨.App va vb, rfl, ?_⟩⟩
              obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hn hraw
              exact ⟨_, _, rfl, (hr1 va rfl ra ha).mono hx2.cells, hr2 vb rfl rb (hb.mono hx1.cells)⟩
        · -- Bind
          rename_i k a b
          obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun r hr => by cases hr⟩
          | some val =>
            have hval : val.val = depth.val + 1 := by
              have := U32.checked_add_bv_spec depth 1#u32
              simp only [lift] at ho1
              rw [Result.ok_injective ho1] at this
              exact this.2.1
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            obtain ⟨hst1, hx1, hn1, hr1⟩ := ih _ _ _ _ h1 hok ht
            cases o2 with
            | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, hn1, fun r hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              obtain ⟨hst2, hx2, hn2, hr2⟩ := ih _ _ _ _ h2 hst1 (hx1.cells _ _ ht)
              cases o3 with
              | none =>
                cases Result.ok_injective hsm; exact ⟨hst2, hx1.trans hx2, fun N h => hn2 N (hn1 N h), fun r hr => by cases hr⟩
              | some vb =>
                cases Result.ok_injective hsm
                refine ⟨hst2, hx1.trans hx2, fun N h => hn2 N (hn1 N h), fun raw hraw => ?_⟩
                cases k with
                | true =>
                  simp only [ShapeAt, ↓reduceIte] at hn
                  refine ⟨.Lam va vb, rfl, ?_⟩
                  obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hn hraw
                  have := hr2 vb rfl rb (hb.mono hx1.cells)
                  rw [hval] at this
                  exact ⟨_, _, rfl, (hr1 va rfl ra ha).mono hx2.cells, this⟩
                | false =>
                  simp only [ShapeAt, Bool.false_eq_true, ↓reduceIte] at hn
                  refine ⟨.Pi va vb, rfl, ?_⟩
                  obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hn hraw
                  have := hr2 vb rfl rb (hb.mono hx1.cells)
                  rw [hval] at this
                  exact ⟨_, _, rfl, (hr1 va rfl ra ha).mono hx2.cells, this⟩
        · -- Let
          rename_i a x b
          simp only [ShapeAt] at hn
          obtain ⟨o1, ho1, hsm⟩ := bind_eq_ok hsm
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hok, TermArenasExtend.refl _, fun _ h => h, fun r hr => by cases hr⟩
          | some val =>
            have hval : val.val = depth.val + 1 := by
              have := U32.checked_add_bv_spec depth 1#u32
              simp only [lift] at ho1
              rw [Result.ok_injective ho1] at this
              exact this.2.1
            obtain ⟨⟨o2, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
            obtain ⟨hst1, hx1, hn1, hr1⟩ := ih _ _ _ _ h1 hok ht
            cases o2 with
            | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, hn1, fun r hr => by cases hr⟩
            | some va =>
              obtain ⟨⟨o3, st2⟩, h2, hsm⟩ := bind_eq_ok hsm
              obtain ⟨hst2, hx2, hn2, hr2⟩ := ih _ _ _ _ h2 hst1 (hx1.cells _ _ ht)
              cases o3 with
              | none =>
                cases Result.ok_injective hsm; exact ⟨hst2, hx1.trans hx2, fun N h => hn2 N (hn1 N h), fun r hr => by cases hr⟩
              | some vx =>
                obtain ⟨⟨o4, st3⟩, h3, hsm⟩ := bind_eq_ok hsm
                obtain ⟨hst3, hx3, hn3, hr3⟩ := ih _ _ _ _ h3 hst2 (hx2.cells _ _ (hx1.cells _ _ ht))
                cases o4 with
                | none =>
                  cases Result.ok_injective hsm
                  exact ⟨hst3, (hx1.trans hx2).trans hx3, fun N h => hn3 N (hn2 N (hn1 N h)), fun r hr => by cases hr⟩
                | some vb =>
                  cases Result.ok_injective hsm
                  refine ⟨hst3, (hx1.trans hx2).trans hx3, fun N h => hn3 N (hn2 N (hn1 N h)), fun raw hraw => ⟨.Let va vx vb, rfl, ?_⟩⟩
                  obtain ⟨ra, rx, rb, rfl, ha, hxr, hb⟩ := raw_inv hn hraw
                  have := hr3 vb rfl rb ((hb.mono hx1.cells).mono hx2.cells)
                  rw [hval] at this
                  exact ⟨_, _, _, rfl, ((hr1 va rfl ra ha).mono hx2.cells).mono hx3.cells,
                    (hr2 vx rfl rx (hxr.mono hx1.cells)).mono hx3.cells, this⟩
        · -- Proj
          rename_i pn pi a
          simp only [ShapeAt] at hn
          obtain ⟨⟨o1, st1⟩, h1, hsm⟩ := bind_eq_ok hsm
          obtain ⟨hst1, hx1, hn1, hr1⟩ := ih _ _ _ _ h1 hok ht
          cases o1 with
          | none => cases Result.ok_injective hsm; exact ⟨hst1, hx1, hn1, fun r hr => by cases hr⟩
          | some va =>
            cases Result.ok_injective hsm
            refine ⟨hst1, hx1, hn1, fun raw hraw => ⟨.Proj pn pi va, rfl, ?_⟩⟩
            obtain ⟨ra, rfl, ha⟩ := raw_inv hn hraw
            exact ⟨_, rfl, hr1 va rfl ra ha⟩
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        exact key
      | inl p =>
        obtain ⟨st1, rebuilt⟩ := p
        obtain ⟨hst1, hx1, hn1, hrb⟩ := key
        obtain ⟨raw, hraw⟩ := hok.terms.decodes e (ArenaWF.some_lt hok.terms.store.packed hpe)
        obtain ⟨node, hmk, hrn⟩ := hrb raw hraw
        obtain ⟨⟨o1, st2⟩, hint, h⟩ := bind_eq_ok h
        obtain ⟨hst2, hx2, hf2⟩ := intern_ok hst1 hmk hint
        have hnames2 : ∀ N, AllCellNames N store → AllCellNames N st2 := fun N hN =>
          AllCellNames.write hst1 (intern_nodeSpec hst1 hmk hint) (hn1 N hN)
            (cellNamesIn_of_rawOfNode hrn (RawNamesIn.close v _ (rawNamesIn_of_cells hN hraw)))
        cases o1 with
        | none =>
          cases Result.ok_injective h
          exact ⟨hst2, hx1.trans hx2, hnames2, fun r hr => by cases hr⟩
        | some val =>
          obtain ⟨st3, hsave, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hx12 := hx1.trans hx2
          have hr2 := found_raw (hf2 val rfl) (hrn.mono hx2.cells)
          obtain ⟨hst3, hc3, hx3⟩ := save_abstract_ok hst2 (hx12.cells _ _ ht) (hraw.mono hx12.cells) hr2 hsave
          refine ⟨hst3, hx12.trans hx3, fun N hN => (hnames2 N hN).congr hc3, fun r hr raw' hraw' => ?_⟩
          cases hr
          rw [hc3, hraw'.functional hraw]
          exact hr2


end Layered.Terms

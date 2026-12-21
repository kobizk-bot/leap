import Layered.Nbe.Physical.Contracts

/-! # Reduction regions

A checkpoint retains the arena prefix and reassigns suffix IDs. Facts about a prefix value may have been established while the suffix was live. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-- Truncating the closedness vector discards every reusable ID. Recover the meaning of
each retained true bit at the mark and transport it to the reinstalled store. -/
theorem ClosedCacheOK.truncate {mark working restored : Rd} {A : Type}
    (read : ValsReadOK mark) (before : StoreExtends mark working)
    (after : StoreExtends mark restored) (cache : ClosedCacheOK working)
    (cut : alloc.vec.Vec.truncate A working.s.closed (alloc.vec.Vec.len mark.s.vals) =
      ok restored.s.closed) : ClosedCacheOK restored := by
  have kept : restored.s.closed.val = working.s.closed.val.take mark.s.vals.val.length := by
    unfold alloc.vec.Vec.truncate at cut
    rw [← Result.ok_injective cut]
    rw [alloc.vec.Vec.from_val]
    simp [alloc.vec.Vec.len]
  intro v hit
  rw [kept] at hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.length_take] at lt
  have bound := (Nat.lt_min.mp lt).1
  rw [List.getElem?_take_of_lt bound] at hit
  obtain ⟨a, ha, closed⟩ := cache v hit
  exact ⟨a, (read.of_prefix before bound ha).mono after, closed⟩

/-- A copied handle retains the represented value and the local context in which it may be used. -/
def CopiedVal (R S : Rd) (G H : Ghost) (v w : nbe.V) : Prop :=
  H.handles.val w = G.handles.val v ∧ ∃ a, ReadsVal R v a ∧ ReadsVal S w a

namespace CopiedVal

variable {R S U : Rd} {G H J : Ghost} {v w u : nbe.V}

theorem read (copy : CopiedVal R S G H v w) {a} (h : ReadsVal R v a) : ReadsVal S w a := by
  obtain ⟨_, b, old, new⟩ := copy
  exact Reads.functional old h ▸ new

/-- A prefix slot is its own copy even if it acquires a memo in the working store. -/
theorem of_prefix (valid : ValsReadOK U) (before : StoreExtends U R) (after : StoreExtends U S)
    (gb : GhostExtends J G U) (ga : GhostExtends J H U) (lt : v.val < U.s.vals.val.length) :
    CopiedVal R S G H v v := by
  obtain ⟨a, read⟩ := valid v _ (List.getElem?_eq_getElem lt)
  exact ⟨(ga.valOrigin read).trans (gb.valOrigin read).symm, a, read.mono before, read.mono after⟩

theorem mono (copy : CopiedVal R S G H v w) (ext : StoreExtends S U) (ghost : GhostExtends H J S) :
    CopiedVal R U G J v w := by
  obtain ⟨origin, a, old, new⟩ := copy
  exact ⟨(ghost.valOrigin new).trans origin, a, old, new.mono ext⟩

theorem trans (first : CopiedVal R S G H v w) (second : CopiedVal S U H J w u) :
    CopiedVal R U G J v u := by
  obtain ⟨origin, a, old, mid⟩ := first
  exact ⟨second.1.trans origin, a, old, second.read mid⟩

/-- Both kinds of one-hop stamps carry the same scope and origin obligations.
A copy changes neither the input nor the result of the cached judgment. -/
theorem stamp {W : World} {judgment : CVal → CVal → Form} {t t' : nbe.V}
    (source : CopiedVal R S G H v w) (target : CopiedVal R S G H t t')
    (locals : LocalTable.Grows G.locals H.locals)
    (memo : ∃ a b, ReadsVal R v a ∧ ReadsVal R t b ∧ ScopedBy a.Below b ∧
      UsableBy (G.handles.val v) (G.handles.val t) ∧
      Evidence W G.locals (G.handles.val v) (judgment a b)) :
    ∃ a b, ReadsVal S w a ∧ ReadsVal S t' b ∧ ScopedBy a.Below b ∧
      UsableBy (H.handles.val w) (H.handles.val t') ∧
      Evidence W H.locals (H.handles.val w) (judgment a b) := by
  obtain ⟨a, b, input, output, scope, usable, evidence⟩ := memo
  rw [source.1, target.1]
  exact ⟨a, b, source.read input, target.read output, scope, usable, evidence.mono_locals locals⟩

theorem whnf {W : World} {slot : nbe.Slot} {t : nbe.V}
    (source : CopiedVal R S G H v w) (target : CopiedVal R S G H slot.whnfMemo t)
    (locals : LocalTable.Grows G.locals H.locals) (cache : CacheOK W G R)
    (hit : R.s.vals.val[v.val]? = some slot) (live : slot.whnfMemo ≠ nbe.NONE) :
    ∃ a b, ReadsVal S w a ∧ ReadsVal S t b ∧ ScopedBy a.Below b ∧
      UsableBy (H.handles.val w) (H.handles.val t) ∧
      Evidence W H.locals (H.handles.val w) (.whnf a b) :=
  source.stamp (judgment := .whnf) target locals (cache.whnf v slot hit live)

theorem domain {W : World} {slot : nbe.Slot} {t : nbe.V}
    (source : CopiedVal R S G H v w) (target : CopiedVal R S G H slot.domainMemo t)
    (locals : LocalTable.Grows G.locals H.locals) (cache : CacheOK W G R)
    (hit : R.s.vals.val[v.val]? = some slot) (live : slot.domainMemo ≠ nbe.NONE) :
    ∃ a b, ReadsVal S w a ∧ ReadsVal S t b ∧ ScopedBy a.Below b ∧
      UsableBy (H.handles.val w) (H.handles.val t) ∧
      Evidence W H.locals (H.handles.val w) (.dom a b) :=
  source.stamp (judgment := .dom) target locals (cache.domain v slot hit live)

end CopiedVal

/-- Captured environments retain their complete cell lists, including holes, and substitution. -/
def CopiedEnv (R S : Rd) (G H : Ghost) (e f : nbe.EnvId) : Prop :=
  H.handles.env f = G.handles.env e ∧ ∃ σ, EnvRep R e σ ∧ EnvRep S f σ

namespace CopiedEnv

variable {R S U : Rd} {G H J : Ghost} {e f k : nbe.EnvId}

theorem read (copy : CopiedEnv R S G H e f) {σ} (h : EnvRep R e σ) : EnvRep S f σ := by
  obtain ⟨_, τ, old, new⟩ := copy
  exact Reads.functional old h ▸ new

theorem of_prefix (valid : EnvsReadOK U) (before : StoreExtends U R) (after : StoreExtends U S)
    (gb : GhostExtends J G U) (ga : GhostExtends J H U) (lt : e.val < U.s.envs.val.length) :
    CopiedEnv R S G H e e := by
  have allocated : (U.envAt e).isSome := by simp [Rd.envAt, lt]
  obtain ⟨node, found⟩ := Option.isSome_iff_exists.mp allocated
  obtain ⟨σ, read⟩ := valid.1 e node found
  exact ⟨(ga.envOrigin read).trans (gb.envOrigin read).symm, σ, read.mono before, read.mono after⟩

theorem mono (copy : CopiedEnv R S G H e f) (ext : StoreExtends S U) (ghost : GhostExtends H J S) :
    CopiedEnv R U G J e f := by
  obtain ⟨origin, σ, old, new⟩ := copy
  exact ⟨(ghost.envOrigin new).trans origin, σ, old, new.mono ext⟩

theorem trans (first : CopiedEnv R S G H e f) (second : CopiedEnv S U H J f k) :
    CopiedEnv R U G J e k := by
  obtain ⟨origin, σ, old, mid⟩ := first
  exact ⟨second.1.trans origin, σ, old, second.read mid⟩

end CopiedEnv

/-- A closure cache hit can coalesce two allocated slots. The common key fixes the
origin on both sides, including the case of a binder with a free variable. -/
theorem CopiedEnv.binderOrigin_eq {W : World} {R S : Rd} {G H : Ghost}
    {v w : nbe.V} {e f : nbe.EnvId} {d b : U32} {ctx : Nat}
    (copy : CopiedEnv R S G H e f)
    (source : G.handles.val v = binderOrigin W ctx (G.handles.env e) d b)
    (target : H.handles.val w = binderOrigin W ctx (H.handles.env f) d b) :
    H.handles.val w = G.handles.val v := by
  rw [source, target, copy.1]

namespace CopiedVal

variable {R S : Rd} {G H : Ghost} {v w : nbe.V} {e f : nbe.EnvId} {d b : U32}

theorem lam (env : CopiedEnv R S G H e f) (origin : H.handles.val w = G.handles.val v)
    (old : R.slotVal v = some (.Lam d e b)) (new : S.slotVal w = some (.Lam d f b)) :
    CopiedVal R S G H v w := by
  obtain ⟨_, σ, r, s⟩ := env
  exact ⟨origin, .lam d σ b, .lam old r, .lam new s⟩

theorem pi (env : CopiedEnv R S G H e f) (origin : H.handles.val w = G.handles.val v)
    (old : R.slotVal v = some (.Pi d e b)) (new : S.slotVal w = some (.Pi d f b)) :
    CopiedVal R S G H v w := by
  obtain ⟨_, σ, r, s⟩ := env
  exact ⟨origin, .pi d σ b, .pi old r, .pi new s⟩

theorem lamType {x y : nbe.V} (env : CopiedEnv R S G H e f) (dom : CopiedVal R S G H x y)
    (origin : H.handles.val w = G.handles.val v)
    (old : R.slotVal v = some (.LamType x e b)) (new : S.slotVal w = some (.LamType y f b)) :
    CopiedVal R S G H v w := by
  obtain ⟨_, σ, r, s⟩ := env
  obtain ⟨_, a, rx, sy⟩ := dom
  exact ⟨origin, .lamType a σ b, .lamType old rx r, .lamType new sy s⟩

theorem unfolded {W : World} {n : U32} {l : nbe.List}
    (copy : CopiedVal R S G H v w) (locals : LocalTable.Grows G.locals H.locals)
    (lvls : ∀ us, R.LvlsReads l us → S.LvlsReads l us)
    (entry : UnfoldedEntry W R G n l v) : UnfoldedEntry W S H n l w := by
  obtain ⟨us, decl, val, hints, a, root, levels, hd, kind, safe, arity, read, closed, origin,
    hroot, evidence⟩ := entry
  exact ⟨us, decl, val, hints, a, root, lvls us levels, hd, kind, safe, arity, copy.read read,
    closed, copy.1.trans origin, hroot, evidence.mono_locals locals⟩

end CopiedVal

/-- A substitution can move, but its parameters and interned list of levels stay fixed.
In particular, the absence of a substitution is distinct from an explicit identity. -/
def CopiedSubst (R S : Rd) (i j : U32) : Prop :=
  ∀ f, R.SubstOptReads i f → S.SubstOptReads j f

namespace CopiedSubst

theorem none {R S : Rd} : CopiedSubst R S nbe.NONE nbe.NONE := by
  intro f h
  rcases h with h | ⟨ne, _⟩
  · exact Or.inl h
  · exact False.elim (ne rfl)

theorem reinstall {R S : Rd} {i j : U32} {old new : nbe.Subst}
    (read : R.s.substs.val[i.val]? = some old) (write : S.s.substs.val[j.val]? = some new)
    (hi : i ≠ nbe.NONE) (hj : j ≠ nbe.NONE) (params : new.params.val = old.params.val)
    (levels : new.levels = old.levels) (lists : ∀ us, R.LvlsReads old.levels us → S.LvlsReads old.levels us) :
    CopiedSubst R S i j := by
  intro f h
  rcases h with ⟨absent, _⟩ | ⟨_, sb, us, stored, values, eq⟩
  · exact False.elim (hi absent)
  cases Option.some.inj (stored.symm.trans read)
  refine Or.inr ⟨hj, new, us, write, ?_, ?_⟩
  · rw [levels]
    exact lists us values
  · rw [params]
    exact eq

end CopiedSubst

/-- Each remapped argument reads as the same code, in the same position. -/
theorem CopiedVal.spine {R S : Rd} {G H : Ghost} {sp sq : U32}
    {xs ys : List nbe.V} {args : List CVal}
    (old : SpineHandles R sp xs) (new : SpineHandles S sq ys)
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys)
    (read : Reads R .spine sp args) : Reads S .spine sq args := by
  obtain ⟨vs, hv, values⟩ := SpineHandles.of_reads read
  cases SpineHandles.functional old hv
  obtain ⟨node, atNode, size, stored⟩ := new
  have length := copies.length_eq
  have arity := values.length_eq
  refine .spine atNode size (length.symm.trans arity) stored ?_
  intro i hi
  exact (List.Forall₂.getElem copies i (by omega) hi).read (List.Forall₂.getElem values i (by omega) (by omega))

theorem CopiedEnv.root {R S : Rd} {G H : Ghost} {e f : nbe.EnvId} {a b : Rd.EnvCore}
    (valid : EnvsReadOK R) (old : R.envAt e = some a) (new : S.envAt f = some b)
    (cons : a.frame_start = nbe.NONE) (empty : a.len = 0#u32)
    (cons' : b.frame_start = nbe.NONE) (empty' : b.len = 0#u32)
    (subst : CopiedSubst R S a.subst b.subst) (origin : H.handles.env f = G.handles.env e) :
    CopiedEnv R S G H e f := by
  obtain ⟨σ, read⟩ := valid.1 e a old
  refine ⟨origin, σ, read, ?_⟩
  cases read with
  | root atNode _ _ sub =>
    cases Option.some.inj (atNode.symm.trans old)
    exact .root new cons' empty' (subst _ sub)
  | cons atNode _ len _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    rw [empty] at len
    cases len
  | dense atNode ne _ _ _ _ _ _ _ _ | frame atNode ne _ _ _ _ _ _ _ _ _ | chain atNode ne _ _ _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact False.elim (ne cons)

theorem CopiedSubst.mono {R S U : Rd} {i j : U32}
    (copy : CopiedSubst R S i j) (ext : StoreExtends S U) : CopiedSubst R U i j :=
  fun _ h => ext.substOpt (copy _ h)

/-- A substitution hit under the same packed key has the same semantic substitution
even if the original root ID has been reused. -/
theorem CopiedSubst.of_key {W : World} {R S : Rd} {key : U64} {i j : U32}
    (source : SubstEntry W R key i) (target : SubstEntry W S key j)
    (lists : ∀ l us, R.LvlsReads l us → S.LvlsReads l us) : CopiedSubst R S i j := by
  obtain ⟨n, ls, d, old, pack, live, decl, read, params, levels⟩ := source
  obtain ⟨m, ks, d', new, pack', live', decl', write, params', levels'⟩ := target
  obtain ⟨rfl, rfl⟩ := pack_inj (pack.symm.trans pack')
  cases Option.some.inj (decl.symm.trans decl')
  exact CopiedSubst.reinstall read write live live' (params'.trans params.symm)
    (levels'.trans levels.symm) (lists _)

theorem CopiedEnv.substRoot {W : World} {R S : Rd} {G H : Ghost}
    {i j : U32} {old new : nbe.Subst} (valid : EnvsReadOK R)
    (source : CacheOK W G R) (target : CacheOK W H S)
    (read : R.s.substs.val[i.val]? = some old) (write : S.s.substs.val[j.val]? = some new)
    (copy : CopiedSubst R S i j) : CopiedEnv R S G H old.root new.root := by
  obtain ⟨a, ha, ca, la, sa⟩ := source.substRoots.2 _ _ read
  obtain ⟨b, hb, cb, lb, sb⟩ := target.substRoots.2 _ _ write
  apply CopiedEnv.root valid ha hb ca la cb lb
  · rw [UScalar.eq_of_val_eq sa, UScalar.eq_of_val_eq sb]
    exact copy
  · rw [source.substRootsOrigin.2 _ _ read, target.substRootsOrigin.2 _ _ write]

theorem CopiedEnv.cons {R S : Rd} {G H : Ghost} {e f : nbe.EnvId} {a b : Rd.EnvCore}
    (valid : EnvsReadOK R) (old : R.envAt e = some a) (new : S.envAt f = some b)
    (cons : a.frame_start = nbe.NONE) (nonempty : a.len ≠ 0#u32)
    (cons' : b.frame_start = nbe.NONE) (size : b.len = a.len)
    (subst : CopiedSubst R S a.subst b.subst) (origin : H.handles.env f = G.handles.env e)
    (value : CopiedVal R S G H a.value b.value) (parent : CopiedEnv R S G H a.parent b.parent) :
    CopiedEnv R S G H e f := by
  obtain ⟨σ, read⟩ := valid.1 e a old
  refine ⟨origin, σ, read, ?_⟩
  cases read with
  | root atNode _ empty _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact False.elim (nonempty empty)
  | cons atNode _ len sub val rest =>
    cases Option.some.inj (atNode.symm.trans old)
    exact .cons new cons' (by rw [size, len]) (subst _ sub) (value.read val) (parent.read rest)
  | dense atNode ne _ _ _ _ _ _ _ _ | frame atNode ne _ _ _ _ _ _ _ _ _ | chain atNode ne _ _ _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact False.elim (ne cons)

/-- Dense frames use their own contiguous argument array. Rebuilding one need not
recreate the sequence of cons nodes from which the dense frame was first formed. -/
theorem CopiedEnv.dense {R S : Rd} {G H : Ghost} {e f : nbe.EnvId} {a b : Rd.EnvCore}
    {xs ys : List nbe.V}
    (valid : EnvsReadOK R) (old : R.envAt e = some a) (new : S.envAt f = some b)
    (frame : a.frame_start ≠ nbe.NONE) (dense : isDenseFrameWord a.frame_start = true)
    (frame' : b.frame_start ≠ nbe.NONE) (dense' : isDenseFrameWord b.frame_start = true)
    (high : DENSE_FRAME_MASK.val ≤ b.frame_start.val)
    (fit : b.frame_start.val - DENSE_FRAME_MASK.val + b.len.val < DENSE_FRAME_MASK.val)
    (size : b.len = a.len) (subst : CopiedSubst R S a.subst b.subst)
    (origin : H.handles.env f = G.handles.env e)
    (length : xs.length = a.len.val)
    (values : ∀ i (hi : i < xs.length), denseFrameValue R.s a.frame_start i = some (xs[i]'hi))
    (values' : ∀ i (hi : i < ys.length), denseFrameValue S.s b.frame_start i = some (ys[i]'hi))
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys) : CopiedEnv R S G H e f := by
  obtain ⟨σ, read⟩ := valid.1 e a old
  refine ⟨origin, σ, read, ?_⟩
  cases read with
  | root atNode none _ _ | cons atNode none _ _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact False.elim (frame none)
  | dense atNode _ _ _ sub count arity stored reads bound =>
    cases Option.some.inj (atNode.symm.trans old)
    have len := copies.length_eq
    refine .dense new frame' dense' high (subst _ sub) (by rw [size]; omega)
      (by omega) values' ?_ ⟨fit, size.symm ▸ bound.2⟩
    intro i hi
    have xi : i < xs.length := by omega
    have cell := Option.some.inj ((values i xi).symm.trans (stored i (by omega)))
    have cp := List.Forall₂.getElem copies i xi hi
    rw [cell] at cp
    exact cp.read (reads i (by omega))
  | frame atNode _ sparse _ _ _ _ _ _ _ _ | chain atNode _ sparse _ _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact absurd (dense.symm.trans sparse) (by decide)

/-- For a sparse frame the copy plan visits only the set bits of the mask.
The predicate covers both inline captures and offsets in the shared array. -/
def CopiedCells (R S : Rd) (G H : Ghost) (a b : FrameRegion) : Prop :=
  ∀ (i : Nat), a.mask.val.testBit i = true → ∀ v, frameValue R.s a i = some v →
    ∃ w, frameValue S.s b i = some w ∧ CopiedVal R S G H v w

theorem CopiedCells.read {R S : Rd} {G H : Ghost} {a b : FrameRegion}
    {cells : List (Option CVal)} (copy : CopiedCells R S G H a b)
    (holes : ∀ i, i < cells.length → (cells[i]? = some none ↔ a.mask.val.testBit i = false))
    (someCell : ∀ i x, cells[i]? = some (some x) → (frameValue R.s a i).isSome)
    (values : ∀ i x, cells[i]? = some (some x) → ∀ v, frameValue R.s a i = some v → ReadsVal R v x)
    (i : Nat) (x : CVal) (cell : cells[i]? = some (some x)) :
    ∃ w, frameValue S.s b i = some w ∧ ReadsVal S w x := by
  have bit : a.mask.val.testBit i = true := by
    have lt := (List.getElem?_eq_some_iff.mp cell).1
    cases h : a.mask.val.testBit i with
    | true => rfl
    | false =>
      have absent := (holes i lt).mpr h
      rw [cell] at absent
      cases absent
  obtain ⟨v, atV⟩ := Option.isSome_iff_exists.mp (someCell i x cell)
  obtain ⟨w, atW, copied⟩ := copy i bit v atV
  exact ⟨w, atW, copied.read (values i x cell v atV)⟩

/-- Preserve the width of every sparse chunk, even when its highest set bit is
below the end of the chunk. A zero mask is valid, including at length zero. -/
theorem CopiedEnv.sparse {R S : Rd} {G H : Ghost} {e f : nbe.EnvId} {a b : Rd.EnvCore}
    (valid : EnvsReadOK R) (old : R.envAt e = some a) (new : S.envAt f = some b)
    (frame : a.frame_start ≠ nbe.NONE) (sparse : isDenseFrameWord a.frame_start = false)
    (frame' : b.frame_start ≠ nbe.NONE) (sparse' : isDenseFrameWord b.frame_start = false)
    (size : b.len = a.len) (mask : b.region.mask = a.region.mask)
    (subst : CopiedSubst R S a.subst b.subst) (origin : H.handles.env f = G.handles.env e)
    (parent : 64 < a.len.val → CopiedEnv R S G H a.parent b.parent) (copies : CopiedCells R S G H a.region b.region) :
    CopiedEnv R S G H e f := by
  obtain ⟨σ, read⟩ := valid.1 e a old
  refine ⟨origin, σ, read, ?_⟩
  cases read with
  | root atNode none _ _ | cons atNode none _ _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact False.elim (frame none)
  | dense atNode _ dense _ _ _ _ _ _ _ =>
    cases Option.some.inj (atNode.symm.trans old)
    exact absurd (dense.symm.trans sparse) (by decide)
  | frame atNode _ _ fr bound sub length holes someCell vals cap =>
    cases Option.some.inj (atNode.symm.trans old)
    cases fr
    have transfer := copies.read holes someCell vals
    refine .frame new frame' sparse' rfl (by rw [mask, size]; exact bound)
      (subst _ sub) (by rw [size]; exact length) (by rw [mask]; exact holes) ?_ ?_ (by rw [size]; exact cap)
    · intro i x cell
      obtain ⟨w, hw, _⟩ := transfer i x cell
      exact Option.isSome_iff_exists.mpr ⟨w, hw⟩
    · intro i x cell v hv
      obtain ⟨w, hw, read⟩ := transfer i x cell
      exact Option.some.inj (hw.symm.trans hv) ▸ read
  | chain atNode _ _ fr width sub rest tail length total holes someCell vals =>
    cases Option.some.inj (atNode.symm.trans old)
    cases fr
    have transfer := copies.read holes someCell vals
    refine .chain new frame' sparse' rfl width (subst _ sub) ((parent (by omega)).read rest)
      tail length (by rw [size]; exact total) (by rw [mask]; exact holes) ?_ ?_
    · intro i x cell
      obtain ⟨w, hw, _⟩ := transfer i x cell
      exact Option.isSome_iff_exists.mpr ⟨w, hw⟩
    · intro i x cell v hv
      obtain ⟨w, hw, read⟩ := transfer i x cell
      exact Option.some.inj (hw.symm.trans hv) ▸ read

/-- Shared and inline spine arguments have the same origins after remapping. -/
theorem CopiedVal.origins {R S : Rd} {G H : Ghost} {xs ys : List nbe.V}
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys) :
    ys.map H.handles.val = xs.map G.handles.val := by
  induction copies with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.1, ih]

def CopiedHead (R S : Rd) (G H : Ghost) (h k : nbe.Head) : Prop :=
  headOrigin H S k = headOrigin G R h ∧
  (∀ a, Reads R .head h a → Reads S .head k a) ∧
  (HeadChildrenUsable G R h (headOrigin G R h) → HeadChildrenUsable H S k (headOrigin H S k))

namespace CopiedHead

variable {R S : Rd} {G H : Ghost} {v w : nbe.V}

theorem rigid (i : U32) (copy : CopiedVal R S G H v w) :
    CopiedHead R S G H (.Var i v) (.Var i w) := by
  refine ⟨copy.1, ?_, fun _ => trivial⟩
  intro a read
  cases read with
  | rigid ty => exact .rigid (copy.read ty)

theorem proj (n i : U32) (copy : CopiedVal R S G H v w) :
    CopiedHead R S G H (.Proj n i v) (.Proj n i w) := by
  refine ⟨copy.1, ?_, fun _ => trivial⟩
  intro a read
  cases read with
  | proj recv => exact .proj (copy.read recv)

theorem stuck (copy : CopiedVal R S G H v w) :
    CopiedHead R S G H (.Stuck v) (.Stuck w) := by
  refine ⟨copy.1, ?_, fun _ => trivial⟩
  intro a read
  cases read with
  | stuck fn hst => exact .stuck (copy.read fn) hst

theorem letVal {tv tw : nbe.V} (copyV : CopiedVal R S G H v w) (copyT : CopiedVal R S G H tv tw) :
    CopiedHead R S G H (.Let v tv) (.Let w tw) := by
  refine ⟨by simp only [headOrigin, copyV.1, copyT.1], ?_, ?_⟩
  · intro a read
    cases read with
    | letVal hv htv => exact .letVal (copyV.read hv) (copyT.read htv)
  · intro hu
    simp only [HeadChildrenUsable, headOrigin, copyV.1, copyT.1] at hu ⊢
    exact hu

theorem const (n : U32) (ls : nbe.List) (c : nbe.Class)
    (levels : ∀ us, R.LvlsReads ls us → S.LvlsReads ls us) :
    CopiedHead R S G H (.Const n ls c) (.Const n ls c) := by
  refine ⟨rfl, ?_, fun _ => trivial⟩
  intro a read
  cases read with
  | const h => exact .const (levels _ h)

/-- Local publication forces commit. On any rollback both the head and its type
belong to the prefix. -/
theorem loc {i : U32} {info : nbe.LocalInfo}
    (old : R.s.locals.val[i.val]? = some info) (new : S.s.locals.val[i.val]? = some info)
    (head : CopiedVal R S G H info.head info.head) (ty : CopiedVal R S G H info.ty info.ty) :
    CopiedHead R S G H (.Local i) (.Local i) := by
  refine ⟨?_, ?_, fun _ => trivial⟩
  · simp only [headOrigin, new, old, head.1]
  · intro a read
    cases read with
    | loc stored typeRead =>
      cases Option.some.inj (stored.symm.trans old)
      exact .loc new (ty.read typeRead)

end CopiedHead

theorem CopiedVal.neutral {R S : Rd} {G H : Ghost} {v w : nbe.V} {h k : nbe.Head} {sp sq : U32}
    {xs ys : List nbe.V} (valid : ValsReadOK R)
    (old : R.slotVal v = some (.Neutral h sp)) (new : S.slotVal w = some (.Neutral k sq))
    (oldSpine : SpineHandles R sp xs) (newSpine : SpineHandles S sq ys)
    (head : CopiedHead R S G H h k) (copies : List.Forall₂ (CopiedVal R S G H) xs ys)
    (source : NeuOriginOK G R) (target : NeuOriginOK H S) : CopiedVal R S G H v w := by
  constructor
  · rw [(target w k sq ys new newSpine).1, (source v h sp xs old oldSpine).1, head.1, CopiedVal.origins copies]
  · obtain ⟨slot, hit, _⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨a, read⟩ := valid v slot hit
    refine ⟨a, read, ?_⟩
    cases read with
    | neutral raw hd args =>
      cases Option.some.inj (raw.symm.trans old)
      exact .neutral new (head.2.1 _ hd) (CopiedVal.spine oldSpine newSpine copies args)
    | _ => simp_all

/-- A checkpoint drops trail entries for suffix IDs. Every surviving step leads
to the same code, even when the current value itself moved. -/
theorem TrailOK.checkpoint {W : World} {G H : Ghost} {en out : nbe.Engine} {cur next : nbe.V}
    {a : CVal} {trail kept : List nbe.V}
    (steps : TrailOK W G en cur a trail)
    (root : CopiedVal (EngineRd en) (EngineRd out) G H cur next)
    (retained : ∀ v ∈ kept, v ∈ trail ∧ CopiedVal (EngineRd en) (EngineRd out) G H v v)
    (locals : LocalTable.Grows G.locals H.locals) : TrailOK W H out next a kept := by
  intro v mem
  obtain ⟨prior, copy⟩ := retained v mem
  obtain ⟨slot, head, spine, code, hit, neutral, read, scope, uses, ev⟩ := steps v prior
  have tag : code.IsNeutral := ReadsVal.isNeutral_of_slot read (head := head) (spine := spine)
    (by simp only [Rd.slotVal, hit, Option.map_some, neutral])
  have now := copy.read read
  obtain ⟨raw, atV⟩ := Option.isSome_iff_exists.mp (ReadsVal.isSome now)
  obtain ⟨stored, get, _⟩ := Option.map_eq_some_iff.mp atV
  obtain ⟨h, sp, eq⟩ := ReadsVal.neutral_slot now tag get
  exact ⟨stored, h, sp, code, get, eq, now, scope, by rw [copy.1, root.1]; exact uses,
    by rw [copy.1]; exact ev.mono_locals locals⟩

theorem VisitedPair.checkpoint {W : World} {G H : Ghost} {R S : Rd}
    {x y x' y' : nbe.V} {a b : CVal} {key : U64} {mark : Nat}
    (pair : VisitedPair W R G x y a b key)
    (left : CopiedVal R S G H x x') (right : CopiedVal R S G H y y')
    (hi : key.val / 2 ^ 32 < mark) (lo : key.val % 2 ^ 32 < mark)
    (kept : ∀ v : nbe.V, v.val < mark → CopiedVal R S G H v v)
    (locals : LocalTable.Grows G.locals H.locals) : VisitedPair W S H x' y' a b key := by
  obtain ⟨u, v, p, q, packed, first, second, uses, derive⟩ := pair
  have bound : v.val < 2 ^ 32 := v.hBounds
  have cu := kept u (by omega)
  have cv := kept v (by omega)
  refine ⟨u, v, p, q, packed, cu.read first, cv.read second, ?_, ?_⟩
  · rw [cu.1, cv.1, left.1, right.1]
    exact uses
  · rw [cu.1, cv.1]
    intro Δ ext
    exact derive Δ (fun i l h => ext i l (locals _ _ _ h))

/-- A successful conversion can publish a visited pair after closing a frame whenever
both halves still index the retained arena. No suffix ID can acquire its proof. -/
theorem conversion_of_retained_pair {W : World} {G H : Ghost} {R S : Rd}
    {key : U64} {limit : Nat}
    (entry : ∃ (u v : nbe.V) (p q : CVal),
      key.val = u.val * 2 ^ 32 + v.val ∧ ReadsVal R u p ∧ ReadsVal R v q ∧
      ConversionEvidence W G.locals ((G.handles.val u).join (G.handles.val v)) p q)
    (hi : key.val / 2 ^ 32 < limit) (lo : key.val % 2 ^ 32 < limit)
    (kept : ∀ v : nbe.V, v.val < limit → CopiedVal R S G H v v)
    (locals : LocalTable.Grows G.locals H.locals) :
    ∃ (u v : nbe.V) (p q : CVal),
      key.val = u.val * 2 ^ 32 + v.val ∧ ReadsVal S u p ∧ ReadsVal S v q ∧
      ConversionEvidence W H.locals ((H.handles.val u).join (H.handles.val v)) p q := by
  obtain ⟨u, v, p, q, packed, first, second, evidence⟩ := entry
  have bound : v.val < 2 ^ 32 := v.hBounds
  have cu := kept u (by omega)
  have cv := kept v (by omega)
  exact ⟨u, v, p, q, packed, cu.read first, cv.read second,
    by rw [cu.1, cv.1]; exact evidence.mono_locals locals⟩

end Layered.Nbe.Physical

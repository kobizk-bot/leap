import Layered.Nbe.WorldMono
import Layered.Nbe.Physical.InitEngine

/-!
# Engine Invariants under World Extension

The evidence an engine store keeps is a set of derivations over the world; derivations stay valid in
every extension of the world, and so do the store tables that read the world's nodes, levels and
declarations. Closure slots carry source terms that lie wholly in the world, so their free variables
are the same in every extension; hence `Inv` and `StoreInv` hold in every extension that the engine
still matches.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe.Physical

variable {W W' : World}

theorem Evidence.mono_world (hX : WorldExtends W W') {T : LocalTable} {o : LocalOrigin} {f : Form}
    (h : Evidence W T o f) : Evidence W' T o f :=
  fun Δ hc ha => (h Δ hc ha).mono_world hX

theorem ConversionEvidence.mono_world (hX : WorldExtends W W') {T : LocalTable} {o : LocalOrigin}
    {a b : CVal} (h : ConversionEvidence W T o a b) : ConversionEvidence W' T o a b :=
  fun Δ hc ha => (h Δ hc ha).imp (·.mono_world hX) (·.mono_world hX)

theorem ScopedEvidence.mono_world (hX : WorldExtends W W') {G : Ghost} {o : LocalOrigin} {s : Nat}
    {f : Form} (h : ScopedEvidence W G o s f) : ScopedEvidence W' G o s f := by
  obtain ⟨info, hi, hd⟩ := h
  exact ⟨info, hi, fun Δ h1 h2 h3 h4 h5 h6 => (hd Δ h1 h2 h3 h4 h5 h6).mono_world hX⟩

theorem InferEvidence.mono_world (hX : WorldExtends W W') {G : Ghost} {o : LocalOrigin} {s : Nat}
    {σ : CEnv} {e : U32} {τ : CVal} (h : InferEvidence W G o s σ e τ) : InferEvidence W' G o s σ e τ :=
  ⟨fun h0 => (h.1 h0).mono_world hX, fun h0 => (h.2.1 h0).mono_world hX,
    fun h0 h1 => (h.2.2 h0 h1).mono_world hX⟩

theorem Avoids.node_some {e : U32} {i : Nat} (h : Avoids W e i) : ∃ n, W.node e = some n := by
  cases h <;> exact ⟨_, ‹_›⟩

/-- A term avoiding some index lies wholly in `W`, so the extension avoids no more indices of it. -/
theorem Avoids.of_world (hX : WorldExtends W W') {e : U32} {N : Nat} (hN : Avoids W e N) :
    ∀ i, Avoids W' e i → Avoids W e i := by
  induction hN with
  | bound hn _ =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all [Avoids.bound]
  | free hn => intro i _; exact .free hn
  | sort hn => intro i _; exact .sort hn
  | const hn => intro i _; exact .const hn
  | nat hn => intro i _; exact .nat hn
  | str hn => intro i _; exact .str hn
  | app hn _ _ iha ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hf ha
    exact .app hn (iha _ hf) (ihb _ ha)
  | lam hn _ _ iha ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hd hb
    exact .lam hn (iha _ hd) (ihb _ hb)
  | pi hn _ _ iha ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hd hb
    exact .pi hn (iha _ hd) (ihb _ hb)
  | letE hn _ _ _ iht ihv ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i ht hv hb
    exact .letE hn (iht _ ht) (ihv _ hv) (ihb _ hb)
  | proj hn _ ihs =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hs
    exact .proj hn (ihs _ hs)

theorem ExactVarsEntry.mono_world (hX : WorldExtends W W') {e : U32} {vars : alloc.vec.Vec U32}
    (h : ExactVarsEntry W e vars) : ExactVarsEntry W' e vars := by
  obtain ⟨hp, hiff⟩ := h
  -- An index beyond every variable is avoided in `W`.
  have hNav : Avoids W e ((vars.val.map (·.val)).sum + 1) := by
    by_contra hna
    obtain ⟨x, hx, hxv⟩ := (hiff _).mpr hna
    have : x.val ≤ (vars.val.map (·.val)).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)
    omega
  exact ⟨hp, fun i => ⟨fun hx ha => (hiff i).mp hx (Avoids.of_world hX hNav i ha),
    fun hn => (hiff i).mpr (fun ha => hn (ha.mono_world hX))⟩⟩

theorem _root_.Layered.Nbe.LvlMatchesSrc.mono_world (hX : WorldExtends W W') {a : verified_arena.Arena level_ast.Univ}
    {r l : U32} (h : LvlMatchesSrc W a r l) : LvlMatchesSrc W' a r l := by
  induction h with
  | zero h1 h2 => exact .zero h1 (hX.srcLevel _ _ h2)
  | param h1 h2 => exact .param h1 (hX.srcLevel _ _ h2)
  | succ h1 h2 _ ih => exact .succ h1 (hX.srcLevel _ _ h2) ih
  | max h1 h2 _ _ iha ihb => exact .max h1 (hX.srcLevel _ _ h2) iha ihb
  | imax h1 h2 _ _ iha ihb => exact .imax h1 (hX.srcLevel _ _ h2) iha ihb

theorem _root_.Layered.Nbe.LvlsMatchesSrc.mono_world (hX : WorldExtends W W') {R : Rd} {l : nbe.List} {js : List U32}
    (h : LvlsMatchesSrc W R l js) : LvlsMatchesSrc W' R l js := by
  obtain ⟨sl, hsl, hfor⟩ := h
  exact ⟨sl, hsl, hfor.imp (fun _ _ hm => hm.mono_world hX)⟩

/-- A declared name keeps its class. -/
theorem _root_.Layered.Nbe.WorldExtends.cls_of_decl (hX : WorldExtends W W') {n : U32} (h : (W.decl n).isSome) :
    W'.cls n = W.cls n := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  unfold World.cls
  rw [hX.decl _ _ hd, hd]

variable {R : Rd} {G : Ghost}

theorem _root_.Layered.Nbe.ImportedTableOK.mono_world (hX : WorldExtends W W') (h : ImportedTableOK W R) :
    ImportedTableOK W' R := fun k r hk => by
  obtain ⟨l, u, h1, h2, h3, h4⟩ := h k r hk
  exact ⟨l, u, h1, hX.level _ _ h2, h3, h4.mono_world hX⟩

theorem _root_.Layered.Nbe.ConstListsTableOK.mono_world (hX : WorldExtends W W') (h : ConstListsTableOK W R) :
    ConstListsTableOK W' R := fun k l hk => by
  obtain ⟨e, n, tus, ls, h1, h2, h3, h4, h5⟩ := h k l hk
  exact ⟨e, n, tus, ls, h1, hX.node _ _ h2, World.args_mono hX h3, h4, h5.mono_world hX⟩

theorem ConstSubstListsOK.mono_world (hX : WorldExtends W W') (h : ConstSubstListsOK W R) :
    ConstSubstListsOK W' R := fun k l hk => by
  obtain ⟨s, e, n, f, tus, us, h1, h2, h3, h4, h5⟩ := h k l hk
  exact ⟨s, e, n, f, tus, us, h1, h2, hX.node _ _ h3, World.args_mono hX h4, h5⟩

theorem LiteralsOK.mono_world (hX : WorldExtends W W') (h : LiteralsOK W R) : LiteralsOK W' R :=
  fun id v hm => (h id v hm).imp (fun ⟨k, h1, h2⟩ => ⟨k, hX.node _ _ h1, h2⟩)
    (fun ⟨s, h1, h2⟩ => ⟨s, hX.node _ _ h1, h2⟩)

theorem SubstIdsOK.mono_world (hX : WorldExtends W W') (h : SubstIdsOK W R) : SubstIdsOK W' R :=
  fun k s1 hk => by
    obtain ⟨n, ls, d, sb, h1, h2, h3, h4, h5, h6⟩ := h k s1 hk
    exact ⟨n, ls, d, sb, h1, h2, hX.decl _ _ h3, h4, h5, h6⟩

theorem KeyEnvCacheOK.mono_world (hX : WorldExtends W W') (h : KeyEnvCacheOK W G R) :
    KeyEnvCacheOK W' G R :=
  { h with
    exactVars := fun e vars hm => ExactVarsEntry.mono_world hX (h.exactVars e vars hm)
    sparseKeys := fun k keyEnv hk => by
      obtain ⟨env1, e, σ, σ', h1, h2, h3, h4, h5, h6⟩ := h.sparseKeys k keyEnv hk
      exact ⟨env1, e, σ, σ', h1, h2, h3, h4.mono_world hX, h5, h6⟩ }

theorem CacheOK.mono_world (hX : WorldExtends W W') (h : CacheOK W G R) : CacheOK W' G R :=
  { h with
    whnf := fun v slot hs hm => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.whnf v slot hs hm
      exact ⟨a, b, h1, h2, h3, h4, h5.mono_world hX⟩
    domain := fun v slot hs hm => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.domain v slot hs hm
      exact ⟨a, b, h1, h2, h3, h4, h5.mono_world hX⟩
    red := fun v slot hs hm hm' => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.red v slot hs hm hm'
      exact ⟨a, b, h1, h2, h3, h4, h5.mono_world hX⟩
    props := fun v b hm => by
      obtain ⟨a, h1, h2⟩ := h.props v b hm
      exact ⟨a, h1, h2.mono_world hX⟩
    eval := fun k v hk => by
      obtain ⟨env, e, σ, a, h1, h2, h3, h4, h5, h6⟩ := h.eval k v hk
      exact ⟨env, e, σ, a, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    consts := fun k v hk => by
      obtain ⟨s, e, f, a, h1, h2, h3, h4, h5, h6⟩ := h.consts k v hk
      exact ⟨s, e, f, a, h1, h2, h3, h4, h5, fun σ hσ => (h6 σ hσ).mono_world hX⟩
    types := fun v t hm => by
      obtain ⟨a, τ, h1, h2, h3, h4, h5⟩ := h.types v t hm
      exact ⟨a, τ, h1, h2, h3, h4, h5.mono_world hX⟩
    checked := fun k t hk => by
      obtain ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6⟩ := h.checked k t hk
      exact ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    infer := fun k entry hk => by
      obtain ⟨env, e, σ, τ, h1, h2, h3, h4, h5, h6⟩ := h.infer k entry hk
      exact ⟨env, e, σ, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    constTypes := fun n l t hm => by
      obtain ⟨us, τ, h1, h2, h3, h4, h5⟩ := h.constTypes n l t hm
      exact ⟨us, τ, h1, h2, h3, h4, h5.mono_world hX⟩
    unfolded := fun n l v hm => by
      obtain ⟨us, d, val, hints, a, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.unfolded n l v hm
      exact ⟨us, d, val, hints, a, σ₀, h1, hX.decl _ _ h2, h3, h4, h5, h6, h7, h8, h9, h10.mono_world hX⟩
    equal := fun idx tbl ht k u hk => by
      obtain ⟨x, y, a, b, h1, h2, h3, h4⟩ := h.equal idx tbl ht k u hk
      exact ⟨x, y, a, b, h1, h2, h3, h4.mono_world hX⟩
    insts := fun k v hk => by
      obtain ⟨p, a, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := h.insts k v hk
      exact ⟨p, a, vp, va, vr, h1, h2, h3, h4, h5, h6, h7.mono_world hX⟩
    literals := LiteralsOK.mono_world hX h.literals
    imported := ImportedTableOK.mono_world hX h.imported
    constLists := ConstListsTableOK.mono_world hX h.constLists
    constSubstLists := ConstSubstListsOK.mono_world hX h.constSubstLists
    keyEnv := KeyEnvCacheOK.mono_world hX h.keyEnv
    substIds := SubstIdsOK.mono_world hX h.substIds }

/-- A term avoiding some index lies wholly in `W`, so it has the same free variables in the extension. -/
theorem HasFree.of_world (hX : WorldExtends W W') {e : U32} {N : Nat} (hN : Avoids W e N) :
    HasFree W' e → HasFree W e := by
  induction hN with
  | free hn => intro _; exact .free hn
  | bound hn _ | sort hn | const hn | nat hn | str hn =>
    intro h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
  | app hn _ _ iha ihb =>
    intro h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    all_goals first | exact .appL hn ‹_› | exact .appR hn ‹_›
  | lam hn _ _ iha ihb =>
    intro h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    all_goals first | exact .lamD hn ‹_› | exact .lamB hn ‹_›
  | pi hn _ _ iha ihb =>
    intro h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    all_goals first | exact .piD hn ‹_› | exact .piB hn ‹_›
  | letE hn _ _ _ iht ihv ihb =>
    intro h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    all_goals first | exact .letT hn ‹_› | exact .letV hn ‹_› | exact .letB hn ‹_›
  | proj hn _ ihs =>
    intro h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    exact .proj hn ‹_›

theorem HasFree.mono_world (hX : WorldExtends W W') {e : U32}
    (h : HasFree W e) : HasFree W' e := by
  induction h with
  | free hn => exact .free (hX.node _ _ hn)
  | appL hn _ ih => exact .appL (hX.node _ _ hn) ih
  | appR hn _ ih => exact .appR (hX.node _ _ hn) ih
  | lamD hn _ ih => exact .lamD (hX.node _ _ hn) ih
  | lamB hn _ ih => exact .lamB (hX.node _ _ hn) ih
  | piD hn _ ih => exact .piD (hX.node _ _ hn) ih
  | piB hn _ ih => exact .piB (hX.node _ _ hn) ih
  | letT hn _ ih => exact .letT (hX.node _ _ hn) ih
  | letV hn _ ih => exact .letV (hX.node _ _ hn) ih
  | letB hn _ ih => exact .letB (hX.node _ _ hn) ih
  | proj hn _ ih => exact .proj (hX.node _ _ hn) ih

theorem Binders.mono_world (hX : WorldExtends W W') {ctx table} (hw : ClosureWorldOK W R)
    (h : Binders W G ctx R table) : Binders W' G ctx R table := by
  rintro ⟨pi, d, e, b⟩ v hit
  obtain ⟨slot, live, org⟩ := h _ _ hit
  obtain ⟨⟨_, hd⟩, ⟨_, hb⟩⟩ := hw.1 v d e b (by
    cases pi
    · exact .inl slot
    · exact .inr slot)
  refine ⟨slot, live, ?_⟩
  have xd : HasFree W' d ↔ HasFree W d := ⟨HasFree.of_world hX hd, HasFree.mono_world hX⟩
  have xb : HasFree W' b ↔ HasFree W b := ⟨HasFree.of_world hX hb, HasFree.mono_world hX⟩
  apply org.trans
  unfold binderOrigin
  split
  · next free => rw [ite_eq_left ((or_congr xd xb).mpr free)]
  · next closed => rw [ite_eq_right (fun free => closed ((or_congr xd xb).mp free))]

theorem SubstEntry.mono_world (hX : WorldExtends W W') {k i}
    (h : SubstEntry W R k i) : SubstEntry W' R k i := by
  obtain ⟨n, ls, d, sb, pack, live, decl, read, params, levels⟩ := h
  exact ⟨n, ls, d, sb, pack, live, hX.decl _ _ decl, read, params, levels⟩

theorem InternOK.mono_world (hX : WorldExtends W W') {ctx mark t} (hw : ClosureWorldOK W R)
    (h : InternOK W G ctx R mark t) : InternOK W' G ctx R mark t :=
  { h with
    closures := h.closures.mono_world hX hw
    props := fun v b hm => by
      obtain ⟨a, h1, h2⟩ := h.props v b hm
      exact ⟨a, h1, h2.mono_world hX⟩
    eval := fun k v hk => by
      obtain ⟨env, e, σ, a, h1, h2, h3, h4, h5, h6⟩ := h.eval k v hk
      exact ⟨env, e, σ, a, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    types := fun v t hm => by
      obtain ⟨a, τ, h1, h2, h3, h4, h5⟩ := h.types v t hm
      exact ⟨a, τ, h1, h2, h3, h4, h5.mono_world hX⟩
    checked := fun k t hk => by
      obtain ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6⟩ := h.checked k t hk
      exact ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    infer := fun k entry hk => by
      obtain ⟨env, e, σ, τ, h1, h2, h3, h4, h5, h6⟩ := h.infer k entry hk
      exact ⟨env, e, σ, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    equal := fun idx tbl ht k u hk => by
      obtain ⟨x, y, a, b, h1, h2, h3, h4⟩ := h.equal idx tbl ht k u hk
      exact ⟨x, y, a, b, h1, h2, h3, h4.mono_world hX⟩
    unfolded := fun k v hk => by
      obtain ⟨n, l, pack, us, d, val, hints, a, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        h.unfolded k v hk
      exact ⟨n, l, pack, us, d, val, hints, a, σ₀, h1, hX.decl _ _ h2, h3, h4, h5, h6, h7, h8, h9,
        h10.mono_world hX⟩
    substIds := fun k i hk => (h.substIds k i hk).mono_world hX
    whnf := fun k w hk => by
      obtain ⟨v, hd, sp, a, b, eq, lt, slot, va, wb, bound, usable, ev⟩ := h.whnf k w hk
      exact ⟨v, hd, sp, a, b, eq, lt, slot, va, wb, bound, usable, ev.mono_world hX⟩
    literals := fun id v hm => by
      obtain ⟨entry, org⟩ := h.literals id v hm
      exact ⟨entry.imp (fun ⟨k, h1, h2⟩ => ⟨k, hX.node _ _ h1, h2⟩)
        (fun ⟨s, h1, h2⟩ => ⟨s, hX.node _ _ h1, h2⟩), org⟩ }

theorem ClosureWorldOK.mono_world (hX : WorldExtends W W') (h : ClosureWorldOK W R) : ClosureWorldOK W' R :=
  ⟨fun v d env1 body hsv => by
    obtain ⟨⟨N, hN⟩, ⟨M, hM⟩⟩ := h.1 v d env1 body hsv
    exact ⟨⟨N, hN.mono_world hX⟩, ⟨M, hM.mono_world hX⟩⟩,
   fun v d env1 body hsv => by
    obtain ⟨N, hN⟩ := h.2 v d env1 body hsv
    exact ⟨N, hN.mono_world hX⟩⟩

theorem ClosureOriginOK.mono_world (hX : WorldExtends W W') (h : ClosureOriginOK W G R) :
    ClosureOriginOK W' G R :=
  ⟨fun v d env1 body hsv => by
    obtain ⟨hu, hd, hb⟩ := h.1 v d env1 body hsv
    obtain ⟨⟨N, hN⟩, ⟨M, hM⟩⟩ := h.2.2.1 v d env1 body hsv
    exact ⟨hu, fun hf => hd (HasFree.of_world hX hN hf), fun hf => hb (HasFree.of_world hX hM hf)⟩,
   fun v d env1 body hsv => by
    obtain ⟨hud, hue, hb⟩ := h.2.1 v d env1 body hsv
    obtain ⟨M, hM⟩ := h.2.2.2 v d env1 body hsv
    exact ⟨hud, hue, fun hf => hb (HasFree.of_world hX hM hf)⟩,
   h.2.2.mono_world hX⟩

theorem ValsClassOK.mono_world (hX : WorldExtends W W') (h : ValsClassOK W R) : ValsClassOK W' R :=
  fun v hd sp n ls c hsv hh => (h v hd sp n ls c hsv hh).mono_world hX

theorem ValsStrOK.mono_world (hX : WorldExtends W W') (h : ValsStrOK W R) : ValsStrOK W' R :=
  fun v e hsv => by
    obtain ⟨s, hs⟩ := h v e hsv
    exact ⟨s, hX.node _ _ hs⟩

theorem NativeOK.mono_world (hX : WorldExtends W W')
    (href : ∀ n op, (n, true) ∈ R.s.native.contents.entries →
      W'.natOp n = some op → W.natOp n = some op) (h : NativeOK W R) : NativeOK W' R :=
  fun n yes hm hy op hop => hX.authorized n (h n yes hm hy op (href n op (hy ▸ hm) hop))

theorem RulesOK.mono_world (hX : WorldExtends W W') (h : RulesOK W G R) : RulesOK W' G R :=
  fun n rhs l v hmem => by
    obtain ⟨d, us, σ₀, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h n rhs l v hmem
    exact ⟨d, us, σ₀, a, hX.decl _ _ h1, h2, h3, h4, h5, h6, h7, h8.mono_world hX⟩

theorem ConstInferOK.mono_world (hX : WorldExtends W W') (h : ConstInferOK W G R) : ConstInferOK W' G R :=
  fun k entry hk => by
    obtain ⟨sub, e, n, us, ls, f, d, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      h k entry hk
    refine ⟨sub, e, n, us, ls, f, d, τ, h1, hX.node _ _ h2, World.args_mono hX h3, h4, h5,
      fun hs => (h6 hs).mono_world hX, hX.decl _ _ h7, h8, h9, h10, h11, h12.mono_world hX, ?_⟩
    intro hne
    obtain ⟨info, i1, i2, i3, i4⟩ := h13 hne
    exact ⟨info, i1, i2, i3, fun hs j hj => (i4 hs j hj).mono_world hX⟩

theorem SignaturesOK.mono_world (hX : WorldExtends W W') (h : SignaturesOK W G R) : SignaturesOK W' G R :=
  fun n sig hmem =>
    ⟨fun i hi hb => ((h n sig hmem).1 i hi hb).mono_world hX,
      fun i hi hb => ((h n sig hmem).2 i hi hb).mono_world hX⟩

variable {Δ : Ctx} {en : nbe.Engine}

theorem LocalEvalOK.mono_world (hX : WorldExtends W W') (h : LocalEvalOK W G Δ en) : LocalEvalOK W' G Δ en :=
  fun k v hk => by
    obtain ⟨root, e, σ, a, h1, h2, h3, h4, h5, h6⟩ := h k v hk
    exact ⟨root, e, σ, a, h1, h2, h3, h4, h5, h6.mono_world hX⟩

theorem TrialEvalsOK.mono_world (hX : WorldExtends W W') (h : TrialEvalsOK W G en) : TrialEvalsOK W' G en :=
  fun entry hmem hne => by
    obtain ⟨σ, a, h1, h2, h3, h4, h5⟩ := h entry hmem hne
    exact ⟨σ, a, h1, h2, h3, h4, h5.mono_world hX⟩

theorem OpenLocalsOK.mono_world (hX : WorldExtends W W') (h : OpenLocalsOK W G Δ en) : OpenLocalsOK W' G Δ en :=
  fun lid l hl => by
    obtain ⟨ty, h1, h2⟩ := h lid l hl
    exact ⟨ty, h1, h2.mono_world hX⟩

theorem LocalInferOK.mono_world (hX : WorldExtends W W') (h : LocalInferOK W G Δ en) : LocalInferOK W' G Δ en :=
  fun k v hk => by
    obtain ⟨root, e, σ, τ, h1, h2, h3, h4, h5, h6⟩ := h k v hk
    exact ⟨root, e, σ, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩

theorem LocalsAndExtraOK.mono_world (hX : WorldExtends W W')
    (href : ∀ n op, W'.natOp n = some op → W.natOp n = some op) (h : LocalsAndExtraOK W G Δ en) :
    LocalsAndExtraOK W' G Δ en :=
  { h with
    openLocals := h.openLocals.mono_world hX
    native := h.native.mono_world hX (fun n op _ => href n op)
    rules := h.rules.mono_world hX
    valsStr := h.valsStr.mono_world hX
    localInfer := h.localInfer.mono_world hX
    constInfer := h.constInfer.mono_world hX
    signatures := h.signatures.mono_world hX
    strSupported := fun hs W₀ hX₀ => h.strSupported hs W₀ (hX.trans hX₀) }

/-- The engine invariant holds in every extension of its world that the engine still matches. -/
theorem Inv.mono_world (hX : WorldExtends W W')
    (href : ∀ n op, W'.natOp n = some op → W.natOp n = some op) (hw : WorldMatches W' en) (h : Inv W G Δ en) :
    Inv W' G Δ en :=
  { h with
    world := hw
    binders := h.binders.mono_world hX h.closureOrigin.2.2
    intern := fun f active => (h.intern f active).mono_world hX h.closureOrigin.2.2
    reverseKeys := fun m active i key ge live mem =>
      (h.reverseKeys m active i key ge live mem).mono_world hX
    cache := h.cache.mono_world hX
    valsClass := h.valsClass.mono_world hX
    closureOrigin := h.closureOrigin.mono_world hX
    localEval := h.localEval.mono_world hX
    trialEvals := h.trialEvals.mono_world hX
    extra := h.extra.mono_world hX href }

/-- Transport value storage along a world extension using authorization in the target world for the retained verdicts. -/
theorem StoreInv.mono_world_of_native (hX : WorldExtends W W') {s : nbe.Store} {env : env.Environment}
    (hn : NativeOK W' ⟨s, env⟩) (h : StoreInv W G s env) : StoreInv W' G s env :=
  { h with
    cache := h.cache.mono_world hX
    valsClass := h.valsClass.mono_world hX
    closureOrigin := h.closureOrigin.mono_world hX
    native := hn
    rules := h.rules.mono_world hX
    valsStr := h.valsStr.mono_world hX
    constInfer := h.constInfer.mono_world hX
    signatures := h.signatures.mono_world hX }

/-- Transport the store when the target's recognized native operations on retained positive
entries are recognized in the source. -/
theorem StoreInv.mono_world (hX : WorldExtends W W') {s : nbe.Store} {env : env.Environment}
    (href : ∀ n op, (n, true) ∈ s.native.contents.entries →
      W'.natOp n = some op → W.natOp n = some op) (h : StoreInv W G s env) : StoreInv W' G s env :=
  h.mono_world_of_native hX (h.native.mono_world hX href)


end Layered.Nbe.Physical

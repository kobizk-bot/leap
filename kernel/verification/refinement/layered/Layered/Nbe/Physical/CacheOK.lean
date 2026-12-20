import Layered.Nbe.EnvPrimitiveBE
import Layered.Nbe.LossyTable

/-!
# Physical Store Cache Invariant (`CacheOK`) and Ghost State (`Ghost`)

Route L physical-half cache invariant over pin `9f5a5d8b4d`'s `nbe.Store` layout:
- Zero `ConLeche` dependency (handles and levels read directly).
- Zero `StuckSlot`/`Terminal`/`redWriter`/`whnfWriter` machinery (deleted with
  `WhnfEnd`, `DefinitionDeclines`, `EtaDeclines`).
- `props` tracks BOTH polarities (`b = true` and `b = false`) via
  `Derives W Δ (.isProp a b)`.
- `whnf_or_domain` dual use (`Slot.whnfMemo` / `Slot.domainMemo`) cleanly separated.
- Single generic `CacheOK.of_growth` combinator for concise, fast cache updates.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel

namespace Layered.Nbe.Physical

/-! ### 1. Constants and `Below` Monotonicity -/

def STUCK_VAL : U32 := 4294967294#u32

theorem nbe_stuck_eq : nbe.STUCK = ok STUCK_VAL := by
  unfold nbe.STUCK STUCK_VAL
  rfl

theorem nbe_stuck_ne_none : STUCK_VAL ≠ nbe.NONE := by
  unfold STUCK_VAL nbe.NONE
  decide

def anyScope : Nat := nbe.ANY_SCOPE.val

mutual

theorem CVal.Below.mono {k k' : Nat} (hk : k ≤ k') : ∀ {a : CVal}, a.Below k → a.Below k'
  | .neutral _ _, .neutral hh hargs =>
    .neutral (CHead.Below.mono hk hh) (fun a ha => CVal.Below.mono hk (hargs a ha))
  | .lam _ _ _, .lam hσ => .lam (CEnv.Below.mono hk hσ)
  | .pi _ _ _, .pi hσ => .pi (CEnv.Below.mono hk hσ)
  | .lamType _ _ _, .lamType hd hσ => .lamType (CVal.Below.mono hk hd) (CEnv.Below.mono hk hσ)
  | .sort _, .sort => .sort
  | .nat _, .nat => .nat
  | .str _, .str => .str
  | .unused, .unused => .unused

theorem CHead.Below.mono {k k' : Nat} (hk : k ≤ k') : ∀ {h : CHead}, h.Below k → h.Below k'
  | .rigid _ _, .rigid hl hty => .rigid (by omega) (CVal.Below.mono hk hty)
  | .loc _ _ _ _, .loc hty => .loc (CVal.Below.mono hk hty)
  | .const .., .const => .const
  | .proj .., .proj hr => .proj (CVal.Below.mono hk hr)
  | .stuck _, .stuck hf => .stuck (CVal.Below.mono hk hf)
  | .letVal _ _, .letVal hv hty => .letVal (CVal.Below.mono hk hv) (CVal.Below.mono hk hty)

theorem CEnv.Below.mono {k k' : Nat} (hk : k ≤ k') : ∀ {σ : CEnv}, σ.Below k → σ.Below k'
  | .mk _ _, .mk h => .mk (fun a ha => CVal.Below.mono hk (h a ha))

end

theorem CEnv.Below.cell {k : Nat} {σ : CEnv} {i : Nat} {a : CVal}
    (h : σ.Below k) (hc : σ.cell i = some a) : a.Below k := by
  cases h with
  | mk hc' =>
    rename_i cells
    have hmem : some a ∈ cells := by
      have h1 : cells[i]? = some (some a) := Option.join_eq_some_iff.mp hc
      exact List.mem_of_getElem? h1
    exact hc' a hmem

theorem CEnv.Below.push {k : Nat} {σ : CEnv} {a : CVal}
    (h : σ.Below k) (ha : a.Below k) : (σ.push a).Below k := by
  cases h with
  | mk hc =>
    refine .mk fun b hb => ?_
    rcases List.mem_cons.mp hb with heq | hmem
    · cases heq; exact ha
    · exact hc b hmem

theorem CEnv.Below.root {k : Nat} {f : Option (Assign → Assign)} : (CEnv.mk f []).Below k :=
  .mk fun _ h => nomatch h

theorem CEnv.Below.of_restricts {k : Nat} {σ' σ : CEnv}
    (hres : σ'.Restricts σ) (hσ : σ.Below k) : σ'.Below k := by
  cases σ' with
  | mk f' cells' =>
    refine .mk fun a ha => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have hc' : (CEnv.mk f' cells').cell i = some a := by simp [CEnv.cell, CEnv.cells, hi]
    exact CEnv.Below.cell hσ (hres.2 i a hc')

theorem CVal.Below.neutral_append {k : Nat} {h : CHead} {args : List CVal} {a : CVal}
    (hf : (CVal.neutral h args).Below k) (ha : a.Below k) :
    (CVal.neutral h (args ++ [a])).Below k := by
  cases hf with
  | neutral hh hargs =>
    refine .neutral hh fun b hb => ?_
    rcases List.mem_append.mp hb with h1 | h2
    · exact hargs b h1
    · rw [List.mem_singleton.mp h2]; exact ha

theorem CVal.Below.neutral_proj {k : Nat} {s : CVal} {n : U32} {i : Nat}
    (hs : s.Below k) : (CVal.neutral (.proj n i s) []).Below k :=
  .neutral (.proj hs) (fun _ h => nomatch h)

theorem CVal.Below.neutral_arg {k : Nat} {h : CHead} {args : List CVal} {i : Nat} {r : CVal}
    (hv : (CVal.neutral h args).Below k) (hget : args[i]? = some r) : r.Below k := by
  cases hv with
  | neutral _ hargs => exact hargs r (List.mem_of_getElem? hget)

/-! ### 2. `Derives` Evaluation Agreement Lemma -/

private theorem agree_push {W : World} {e : U32} {σ₁ σ₂ : CEnv} {x : CVal}
    (h : Agree W e σ₁ σ₂) :
    ∀ {e' : U32}, (∀ i, Avoids W e i → Avoids W e' (i + 1)) →
      Agree W e' (σ₁.push x) (σ₂.push x) := by
  intro e' hshift
  refine ⟨h.1, fun i hna => ?_⟩
  cases i with
  | zero => rfl
  | succ i => exact h.2 i (fun ha => hna (hshift i ha))

private theorem agree_sub {W : World} {e e' : U32} {σ₁ σ₂ : CEnv}
    (h : Agree W e σ₁ σ₂) (hsub : ∀ i, Avoids W e i → Avoids W e' i) :
    Agree W e' σ₁ σ₂ :=
  ⟨h.1, fun i hna => h.2 i (fun ha => hna (hsub i ha))⟩

private theorem agree_trans {W : World} {e : U32} {σ₁ σ₂ σ₃ : CEnv}
    (h₁ : Agree W e σ₁ σ₂) (h₂ : Agree W e σ₂ σ₃) : Agree W e σ₁ σ₃ :=
  ⟨h₁.1.trans h₂.1, fun i hm => (h₁.2 i hm).trans (h₂.2 i hm)⟩

private theorem restricts_trans {σ₁ σ₂ σ₃ : CEnv}
    (h₁ : σ₁.Restricts σ₂) (h₂ : σ₂.Restricts σ₃) : σ₁.Restricts σ₃ :=
  ⟨h₁.1.trans h₂.1, fun i v hv => h₂.2 i v (h₁.2 i v hv)⟩

private theorem avoids_bound_false {W : World} {e j : U32} (hn : W.node e = some (.Bound j)) :
    ¬ Avoids W e j.val := by
  intro ha
  cases ha with
  | bound hn' hne => rw [hn] at hn'; cases hn'; exact hne rfl
  | _ => simp_all

private theorem avoids_app_f {W : World} {e f a : U32} {i : Nat}
    (hn : W.node e = some (.App f a)) (ha : Avoids W e i) : Avoids W f i := by
  cases ha with
  | app hn' hf _ => rw [hn] at hn'; cases hn'; exact hf
  | _ => simp_all

private theorem avoids_app_a {W : World} {e f a : U32} {i : Nat}
    (hn : W.node e = some (.App f a)) (ha : Avoids W e i) : Avoids W a i := by
  cases ha with
  | app hn' _ ha' => rw [hn] at hn'; cases hn'; exact ha'
  | _ => simp_all

private theorem avoids_let_v {W : World} {e t v b : U32} {i : Nat}
    (hn : W.node e = some (.Let t v b)) (ha : Avoids W e i) : Avoids W v i := by
  cases ha with
  | letE hn' _ hv _ => rw [hn] at hn'; cases hn'; exact hv
  | _ => simp_all

private theorem avoids_let_b {W : World} {e t v b : U32} {i : Nat}
    (hn : W.node e = some (.Let t v b)) (ha : Avoids W e i) : Avoids W b (i + 1) := by
  cases ha with
  | letE hn' _ _ hb => rw [hn] at hn'; cases hn'; exact hb
  | _ => simp_all

private theorem avoids_proj {W : World} {e n f s : U32} {i : Nat}
    (hn : W.node e = some (.Proj n f s)) (ha : Avoids W e i) : Avoids W s i := by
  cases ha with
  | proj hn' hs => rw [hn] at hn'; cases hn'; exact hs
  | _ => simp_all

/-- Pure operational agreement for `.eval`: if `σ₁` and `σ₂` agree on every
bound variable mentioned by `e` and `σ₁` restricts `σ₂`, then any cache-free
evaluation of `e` under `σ₁` replays under `σ₂`. -/
theorem Derives.eval_agree {W : World} {Δ : Ctx} :
    ∀ {f : Form}, Derives W Δ f →
      ∀ {σ₁ σ₂ : CEnv} {e : U32} {v : CVal},
        f = .eval σ₁ e v → Agree W e σ₁ σ₂ → σ₁.Restricts σ₂ →
        Derives W Δ (.eval σ₂ e v) := by
  intro f hd
  induction hd with
  | bound hn hc =>
    intro σ₁ σ₂ e v heq hag _
    cases heq
    rw [hag.2 _ (avoids_bound_false hn)] at hc
    exact .bound hn hc
  | free hn hl hi =>
    intro σ₁ σ₂ e v heq _ _
    cases heq; exact .free hn hl hi
  | @sort _ σ _ _ u _ hn hl hv =>
    intro σ₁ σ₂ e v heq hag _
    cases heq
    have hsub : ∀ w : Lvl, w.under σ = w.under σ₂ := fun w => by
      funext φ; exact congrArg w (congrFun hag.1 φ)
    exact .sort hn hl (hv.trans (congrArg CVal.sort (hsub u)))
  | @const _ σ _ _ _ ls _ _ hn ha hc hv =>
    intro σ₁ σ₂ e v heq hag _
    cases heq
    have hsub : ∀ w : Lvl, w.under σ = w.under σ₂ := fun w => by
      funext φ; exact congrArg w (congrFun hag.1 φ)
    have hmap : ls.map (·.under σ) = ls.map (·.under σ₂) := by
      simp [hsub]
    exact .const hn ha hc (hv.trans (by rw [hmap]))
  | nat hn =>
    intro σ₁ σ₂ e v heq _ _
    cases heq; exact .nat hn
  | str hn =>
    intro σ₁ σ₂ e v heq _ _
    cases heq; exact .str hn
  | lam hn hag' hres' =>
    intro σ₁ σ₂ e v heq hag hres
    cases heq
    exact .lam hn (agree_trans ⟨hag.1.symm, fun i hm => (hag.2 i hm).symm⟩ hag')
      (restricts_trans hres' hres)
  | pi hn hag' hres' =>
    intro σ₁ σ₂ e v heq hag hres
    cases heq
    exact .pi hn (agree_trans ⟨hag.1.symm, fun i hm => (hag.2 i hm).symm⟩ hag')
      (restricts_trans hres' hres)
  | app hn _ _ happ ihf iha _ =>
    intro σ₁ σ₂ e v heq hag hres
    cases heq
    exact .app hn
      (ihf rfl (agree_sub hag (fun _ ha => avoids_app_f hn ha)) hres)
      (iha rfl (agree_sub hag (fun _ ha => avoids_app_a hn ha)) hres)
      happ
  | letE hn _ _ ihv ihb =>
    intro σ₁ σ₂ e v heq hag hres
    cases heq
    exact .letE hn
      (ihv rfl (agree_sub hag (fun _ ha => avoids_let_v hn ha)) hres)
      (ihb rfl (agree_push hag (fun _ ha => avoids_let_b hn ha)) (hres.push _))
  | proj hn _ hproj ihs _ =>
    intro σ₁ σ₂ e v heq hag hres
    cases heq
    exact .proj hn (ihs rfl (agree_sub hag (fun _ ha => avoids_proj hn ha)) hres) hproj
  | _ => intro _ _ _ _ heq; cases heq

/-! ### 3. Local Origins, Ghost State, and Evidence Predicates -/

/-- Whether a store handle depends on a specific declaration's local context (`context` id). -/
inductive LocalOrigin where
  | independent
  | dependent (context : Nat)
  deriving DecidableEq

namespace LocalOrigin

def join : LocalOrigin → LocalOrigin → LocalOrigin
  | .independent, o => o
  | o, .independent => o
  | .dependent c, .dependent _ => .dependent c

/-- An origin allows a frame if it is independent or matches the frame's local context. -/
def Allows : LocalOrigin → Ctx → Prop
  | .independent, _ => True
  | .dependent c, Δ => Δ.context = c

/-- `r` is usable wherever `k` is allowed. -/
def Refines (r k : LocalOrigin) : Prop :=
  ∀ Δ : Ctx, k.Allows Δ → r.Allows Δ

theorem Refines.refl (o : LocalOrigin) : o.Refines o := fun _ h => h

theorem Refines.trans {a b c : LocalOrigin} (h₁ : a.Refines b) (h₂ : b.Refines c) : a.Refines c :=
  fun Δ hc => h₁ Δ (h₂ Δ hc)

theorem Refines.independent (k : LocalOrigin) : LocalOrigin.independent.Refines k :=
  fun _ _ => trivial

theorem join_allows_left {a b : LocalOrigin} {Δ : Ctx} (h : (a.join b).Allows Δ) : a.Allows Δ := by
  cases a with
  | independent => trivial
  | dependent c =>
    cases b <;> exact h

theorem join_allows_right {a b : LocalOrigin} {Δ : Ctx}
    (h : (a.join b).Allows Δ) (hcompat : ∀ c₁ c₂, a = .dependent c₁ → b = .dependent c₂ → c₁ = c₂) :
    b.Allows Δ := by
  cases a with
  | independent => exact h
  | dependent c₁ =>
    cases b with
    | independent => trivial
    | dependent c₂ =>
      have := hcompat c₁ c₂ rfl rfl
      subst this; exact h

theorem join_assoc (a b c : LocalOrigin) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_independent_left (o : LocalOrigin) : LocalOrigin.independent.join o = o := rfl

theorem join_independent_right (o : LocalOrigin) : o.join .independent = o := by
  cases o <;> rfl

def joinList : List LocalOrigin → LocalOrigin
  | [] => .independent
  | o :: os => o.join (joinList os)

theorem joinList_append (xs ys : List LocalOrigin) :
    joinList (xs ++ ys) = (joinList xs).join (joinList ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, joinList, ih, join_assoc]

theorem joinList_singleton (o : LocalOrigin) : joinList [o] = o :=
  join_independent_right o

theorem join_allows_refines {a b : LocalOrigin} {Δ : Ctx}
    (ha : a.Allows Δ) (hb : b.Allows Δ) :
    (a.join b).Allows Δ ∧ a.Refines (a.join b) ∧ b.Refines (a.join b) := by
  cases a with
  | independent =>
    exact ⟨hb, Refines.independent b, Refines.refl b⟩
  | dependent c1 =>
    cases b with
    | independent =>
      exact ⟨ha, Refines.refl (.dependent c1), Refines.independent (.dependent c1)⟩
    | dependent c2 =>
      have hc : c1 = c2 := ha.symm.trans hb
      subst hc
      exact ⟨ha, Refines.refl (.dependent c1), Refines.refl (.dependent c1)⟩

theorem joinList_allows_refines {os : List LocalOrigin} {a : LocalOrigin} {Δ : Ctx}
    (ha : a.Allows Δ) (hos : ∀ o ∈ os, o.Allows Δ) :
    (a.join (joinList os)).Allows Δ ∧
    a.Refines (a.join (joinList os)) ∧
    ∀ o ∈ os, o.Refines (a.join (joinList os)) := by
  induction os generalizing a with
  | nil =>
    simp only [joinList, join_independent_right]
    exact ⟨ha, Refines.refl a, fun _ h => nomatch h⟩
  | cons o rest ih =>
    have ho : o.Allows Δ := hos o (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := join_allows_refines ha ho
    obtain ⟨h4, h5, h6⟩ := ih h1 (fun x hx => hos x (List.mem_cons_of_mem _ hx))
    rw [joinList, ← join_assoc]
    refine ⟨h4, h2.trans h5, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h3.trans h5
    · exact h6 x hmem

theorem allows_rescope {o : LocalOrigin} {Δ : Ctx} {ps sc u pa}
    (h : o.Allows Δ) : o.Allows (Δ.rescope ps sc u pa) := by
  cases o <;> exact h

end LocalOrigin

theorem origin_join_refines {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) :
    (a.join b).Refines o := by
  intro Δ' hΔ'
  exact (LocalOrigin.join_allows_refines (ha Δ' hΔ') (hb Δ' hΔ')).1

theorem origin_joinList_allows {Δ : Ctx} {os : List LocalOrigin}
    (hall : ∀ y ∈ os, y.Allows Δ) : (LocalOrigin.joinList os).Allows Δ := by
  induction os with
  | nil => trivial
  | cons x xs ih =>
    exact (LocalOrigin.join_allows_refines (hall x (List.mem_cons_self ..))
      (ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)))).1

theorem origin_joinList_refines {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) :
    (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

theorem origin_mem_joinList_refines {Δ : Ctx} {x : LocalOrigin} {os : List LocalOrigin}
    (hx : x ∈ os) (hall : ∀ y ∈ os, y.Allows Δ) :
    x.Refines (LocalOrigin.joinList os) := by
  induction os with
  | nil => cases hx
  | cons y ys ih =>
    have hy : y.Allows Δ := hall y (List.mem_cons_self ..)
    have hys : (LocalOrigin.joinList ys).Allows Δ :=
      origin_joinList_allows (fun z hz => hall z (List.mem_cons_of_mem _ hz))
    have hsplit := LocalOrigin.join_allows_refines hy hys
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hsplit.2.1
    · exact (ih hmem (fun z hz => hall z (List.mem_cons_of_mem _ hz))).trans hsplit.2.2

/-- Mapping from `(contextId, localIndex)` to the fixed local binding entry. -/
abbrev LocalTable := Nat → Nat → Option LocalCode

/-- A frame `Δ` is current under `T` if its locals match `T Δ.context`. -/
def FrameCurrent (Δ : Ctx) (T : LocalTable) : Prop :=
  ∀ i, Δ.locals i = T Δ.context i

theorem FrameCurrent.rescope {Δ : Ctx} {T : LocalTable} {ps sc u pa}
    (h : FrameCurrent Δ T) : FrameCurrent (Δ.rescope ps sc u pa) T := h

/-- Ghost origin assignment for store handles. -/
structure Handles where
  val : nbe.V → LocalOrigin
  env : nbe.EnvId → LocalOrigin
  spine : U32 → LocalOrigin

/-- Scope record keyed by checking scope ID (`s.scopes`). -/
structure ScopeInfo where
  params : List U32
  unsafe_ : Bool
  partial_ : Bool

/-- Ghost state accompanying a store (no `redWriter` / `whnfWriter` needed under Route L!). -/
structure Ghost where
  scopes : Nat → Option ScopeInfo
  locals : LocalTable
  handles : Handles

/-- Monotonic growth of ghost state across append-only store growth. -/
structure GhostExtends (G G' : Ghost) (R : Rd) : Prop where
  scopes : ∀ s info, G.scopes s = some info → G'.scopes s = some info
  locals : ∀ c i l, G.locals c i = some l → G'.locals c i = some l
  vals : ∀ (v : nbe.V) x, R.slotVal v = some x → G'.handles.val v = G.handles.val v
  envs : ∀ (e : nbe.EnvId) x, R.envAt e = some x → G'.handles.env e = G.handles.env e
  spines : ∀ (sp : U32) x, R.s.spines.val[sp.val]? = some x →
    G'.handles.spine sp = G.handles.spine sp

theorem GhostExtends.refl (G : Ghost) (R : Rd) : GhostExtends G G R :=
  ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem GhostExtends.trans {G G' G'' : Ghost} {R R' : Rd}
    (h₁ : GhostExtends G G' R) (h₂ : GhostExtends G' G'' R') (hx : StoreExtends R R') :
    GhostExtends G G'' R :=
  ⟨fun s info hs => h₂.scopes s info (h₁.scopes s info hs),
   fun c i l hl => h₂.locals c i l (h₁.locals c i l hl),
   fun v x hv => (h₂.vals v x (hx.vals v x hv)).trans (h₁.vals v x hv),
   fun e x he => (h₂.envs e x (hx.envs e x he)).trans (h₁.envs e x he),
   fun sp x hs => (h₂.spines sp x (hx.spines _ x hs)).trans (h₁.spines sp x hs)⟩

theorem ReadsVal.isSome {R : Rd} {v : nbe.V} {a : CVal} (h : ReadsVal R v a) :
    (R.slotVal v).isSome := by
  cases h <;> simp_all

theorem EnvRep.isSome {R : Rd} {e : nbe.EnvId} {σ : CEnv} (h : EnvRep R e σ) :
    (R.envAt e).isSome := by
  cases h <;> simp_all

theorem GhostExtends.valOrigin {G G' : Ghost} {R : Rd}
    (h : GhostExtends G G' R) {v a} (hr : ReadsVal R v a) :
    G'.handles.val v = G.handles.val v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ReadsVal.isSome hr)
  exact h.vals v x hx

theorem GhostExtends.envOrigin {G G' : Ghost} {R : Rd}
    (h : GhostExtends G G' R) {env σ} (hr : EnvRep R env σ) :
    G'.handles.env env = G.handles.env env := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (EnvRep.isSome hr)
  exact h.envs env x hx

/-- A result is scoped by its key: below every rigid level the key is below. -/
def ScopedBy (key : Nat → Prop) (r : CVal) : Prop := ∀ k, key k → r.Below k

/-- A cached result handle is usable wherever its key's handles are. -/
def UsableBy (key r : LocalOrigin) : Prop := r.Refines key

/-- A cached result that holds below every rigid binder depth. -/
def Closed (a : CVal) : Prop := ∀ k, a.Below k

theorem Closed.scopedBy {key : Nat → Prop} {a : CVal} (h : Closed a) : ScopedBy key a :=
  fun k _ => h k

/-- A cached judgment replays in every current frame its origin allows. -/
def Evidence (W : World) (T : LocalTable) (origin : LocalOrigin) (f : Form) : Prop :=
  ∀ Δ : Ctx, FrameCurrent Δ T → origin.Allows Δ → Derives W Δ f

/-- An unordered conversion entry retains a derivation in either orientation. -/
def ConversionEvidence (W : World) (T : LocalTable) (origin : LocalOrigin) (a b : CVal) : Prop :=
  ∀ Δ : Ctx, FrameCurrent Δ T → origin.Allows Δ → Derives W Δ (.conv a b) ∨ Derives W Δ (.conv b a)

/-- A judgment checked in scope `stamp` replays in current frames of that scope. -/
def ScopedEvidence (W : World) (G : Ghost) (origin : LocalOrigin) (stamp : Nat) (f : Form) : Prop :=
  ∃ info, G.scopes stamp = some info ∧
    ∀ Δ : Ctx, FrameCurrent Δ G.locals →
      Δ.params = info.params → Δ.scope = stamp →
      Δ.unsafe_ = info.unsafe_ → Δ.partial_ = info.partial_ →
      origin.Allows Δ → Derives W Δ f

/-- An inference cache entry: stamp `0` is `.io`, `anyScope` is `.full` in any scope,
and any other stamp is `.full` in its recorded checking scope. -/
def InferEvidence (W : World) (G : Ghost) (origin : LocalOrigin) (stamp : Nat)
    (σ : CEnv) (e : U32) (τ : CVal) : Prop :=
  (stamp = 0 → Evidence W G.locals origin (.infer .io σ e τ)) ∧
  (stamp = anyScope → Evidence W G.locals origin (.infer .full σ e τ)) ∧
  (stamp ≠ 0 → stamp ≠ anyScope → ScopedEvidence W G origin stamp (.infer .full σ e τ))

/-- Monotonic extension of a `LocalTable` (new opened locals may be added; existing entries stay). -/
def LocalTable.Grows (T T' : LocalTable) : Prop :=
  ∀ c i l, T c i = some l → T' c i = some l

theorem Evidence.mono_locals {W T T' origin f} (hgrow : LocalTable.Grows T T')
    (h : Evidence W T origin f) : Evidence W T' origin f := by
  intro Δ hcur hΔ
  have hExt : LocalsExtends (T Δ.context) Δ.locals := fun i l hl => by
    rw [hcur i]; exact hgrow Δ.context i l hl
  exact (h { Δ with locals := T Δ.context } (fun _ => rfl) (by cases origin <;> exact hΔ)).mono_locals hExt

theorem ConversionEvidence.mono_locals {W T T' origin a b} (hgrow : LocalTable.Grows T T')
    (h : ConversionEvidence W T origin a b) : ConversionEvidence W T' origin a b := by
  intro Δ hcur hΔ
  have hExt : LocalsExtends (T Δ.context) Δ.locals := fun i l hl => by
    rw [hcur i]; exact hgrow Δ.context i l hl
  rcases h { Δ with locals := T Δ.context } (fun _ => rfl) (by cases origin <;> exact hΔ) with h1 | h2
  · exact .inl (h1.mono_locals hExt)
  · exact .inr (h2.mono_locals hExt)

theorem ScopedEvidence.mono {W G G' origin stamp f}
    (hloc : LocalTable.Grows G.locals G'.locals)
    (hsc : ∀ s info, G.scopes s = some info → G'.scopes s = some info)
    (h : ScopedEvidence W G origin stamp f) : ScopedEvidence W G' origin stamp f := by
  obtain ⟨info, hinfo, hder⟩ := h
  refine ⟨info, hsc _ _ hinfo, fun Δ hc hp hscEq hu hpa hΔ => ?_⟩
  have hExt : LocalsExtends (G.locals Δ.context) Δ.locals := fun i l hl => by
    rw [hc i]; exact hloc Δ.context i l hl
  exact (hder { Δ with locals := G.locals Δ.context } (fun _ => rfl) hp hscEq hu hpa (by cases origin <;> exact hΔ)).mono_locals hExt

theorem InferEvidence.mono {W G G' origin stamp σ e τ}
    (hloc : LocalTable.Grows G.locals G'.locals)
    (hsc : ∀ s info, G.scopes s = some info → G'.scopes s = some info)
    (h : InferEvidence W G origin stamp σ e τ) : InferEvidence W G' origin stamp σ e τ :=
  ⟨fun h0 => Evidence.mono_locals hloc (h.1 h0),
   fun ha => Evidence.mono_locals hloc (h.2.1 ha),
   fun h0 ha => (h.2.2 h0 ha).mono hloc hsc⟩

/-- Soundness invariant on `s.const_subst_lists`: maps `(subst, expr)` for a `Node.Const`
to the substituted level list `us.map (fun u φ => u (f φ))`. -/
def ConstSubstListsOK (W : World) (R : Rd) : Prop :=
  ∀ (k : U64) (l : nbe.List), TableHas R.s.const_subst_lists k l →
    ∃ (s e n : U32) (f : Assign → Assign) (tus : expr_ast.universe_args.UniverseArgs) (us : List Lvl),
      k.val = s.val * 2 ^ 32 + e.val ∧ R.SubstReads s f ∧
      W.node e = some (.Const n tus) ∧ W.args tus = some us ∧
      R.LvlsReads l (us.map (fun u φ => u (f φ)))

theorem ConstSubstListsOK.mono {W R R'} (h : ConstSubstListsOK W R) (hx : StoreExtends R R')
    (hsame : ∀ k l, TableHas R'.s.const_subst_lists k l → TableHas R.s.const_subst_lists k l) :
    ConstSubstListsOK W R' := by
  intro k l hk
  obtain ⟨s, e, n, f, tus, us, h0, hsub, hnd, hargs, hl⟩ := h k l (hsame k l hk)
  exact ⟨s, e, n, f, tus, us, h0, hx.subst hsub, hnd, hargs, hx.lvls hl⟩

/-! ### 4. Auxiliary Store-Table Predicates (`LiteralsOK`, `NeuOriginOK`) -/

/-- `s.literals` maps Nat/Str source term IDs to their matching store values. -/
def LiteralsOK (W : World) (R : Rd) : Prop :=
  ∀ id v, (id, v) ∈ R.s.literals.contents.entries →
    (∃ k, W.node id = some (.Nat k) ∧ ReadsVal R v (.nat k.val)) ∨
    (∃ s, W.node id = some (.Str s) ∧ ReadsVal R v (.str id))

theorem LiteralsOK.mono {W R R'} (h : LiteralsOK W R) (hx : StoreExtends R R')
    (hmem : ∀ id v, (id, v) ∈ R'.s.literals.contents.entries → (id, v) ∈ R.s.literals.contents.entries) :
    LiteralsOK W R' := by
  intro id v hlk
  rcases h id v (hmem id v hlk) with ⟨k, hn, hr⟩ | ⟨s, hn, hr⟩
  · exact .inl ⟨k, hn, hr.mono hx⟩
  · exact .inr ⟨s, hn, hr.mono hx⟩

/-- Canonical origin of a neutral head. -/
def headOrigin (G : Ghost) (R : Rd) : nbe.Head → LocalOrigin
  | .Const _ _ _ => .independent
  | .Proj _ _ s => G.handles.val s
  | .Stuck f => G.handles.val f
  | .Var _ ty => G.handles.val ty
  | .Let v tv => (G.handles.val v).join (G.handles.val tv)
  | .Local lid =>
    match R.s.locals.val[lid.val]? with
    | some info => G.handles.val info.head
    | none => .independent

/-- Head-relative child usability: for multi-child heads (`Head.Let v tv`), every child is
usable wherever the head's own origin `o` is allowed (overcoming left-biased `LocalOrigin.join`). -/
def HeadChildrenUsable (G : Ghost) (_R : Rd) (h : nbe.Head) (o : LocalOrigin) : Prop :=
  match h with
  | .Let v tv => UsableBy o (G.handles.val v) ∧ UsableBy o (G.handles.val tv)
  | _ => True

/-- Every neutral slot in `R.s.vals` carries the exact origin determined by its head
and spine argument handles, every spine argument is usable wherever the neutral is,
and multi-child heads keep their children usable at the head's own origin. -/
def NeuOriginOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (v : nbe.V) (h : nbe.Head) (sp : U32) (vs : List nbe.V),
    R.slotVal v = some (.Neutral h sp) →
    SpineHandles R sp vs →
    G.handles.val v = (headOrigin G R h).join (LocalOrigin.joinList (vs.map G.handles.val)) ∧
    (∀ u ∈ vs, UsableBy (G.handles.val v) (G.handles.val u)) ∧
    HeadChildrenUsable G R h (headOrigin G R h)

theorem headOrigin_mono {G G' R R'} (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hlocHead : ∀ (lid : U32) (info : nbe.LocalInfo), R.s.locals.val[lid.val]? = some info →
      (R.slotVal info.head).isSome)
    {h : nbe.Head} {ch : CHead} (hr : Reads R .head h ch) :
    headOrigin G' R' h = headOrigin G R h := by
  cases hr with
  | rigid hty => exact hg.valOrigin hty
  | @loc lid info _ hinfo _ =>
    simp only [headOrigin, hinfo, hx.locals _ _ hinfo]
    obtain ⟨x, hx0⟩ := Option.isSome_iff_exists.mp (hlocHead lid info hinfo)
    exact hg.vals info.head x hx0
  | const _ => rfl
  | proj hs => exact hg.valOrigin hs
  | stuck hf _ => exact hg.valOrigin hf
  | letVal hv htv => simp only [headOrigin, hg.valOrigin hv, hg.valOrigin htv]

theorem headChildrenUsable_mono {G G' R R'} (hg : GhostExtends G G' R)
    {h : nbe.Head} {ch : CHead} {o : LocalOrigin} (hr : Reads R .head h ch)
    (hu : HeadChildrenUsable G R h o) :
    HeadChildrenUsable G' R' h o := by
  cases hr with
  | letVal hv htv =>
    simp only [HeadChildrenUsable, hg.valOrigin hv, hg.valOrigin htv]
    exact hu
  | _ => trivial

theorem NeuOriginOK.head_children_usable {G R} (h : NeuOriginOK G R)
    {v : nbe.V} {hd : nbe.Head} {sp : U32} {vs : List nbe.V}
    (hsv : R.slotVal v = some (.Neutral hd sp)) (hsp : SpineHandles R sp vs) :
    HeadChildrenUsable G R hd (headOrigin G R hd) :=
  (h v hd sp vs hsv hsp).2.2

theorem joinList_map_mono {G G' R} (hg : GhostExtends G G' R) :
    ∀ {vs : List nbe.V} {args : List CVal}, List.Forall₂ (ReadsVal R) vs args →
      LocalOrigin.joinList (vs.map G'.handles.val) = LocalOrigin.joinList (vs.map G.handles.val)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ha hrest => by
    simp only [List.map_cons, LocalOrigin.joinList, hg.valOrigin ha, joinList_map_mono hg hrest]

theorem NeuOriginOK.of_local {G R} (h : NeuOriginOK G R)
    {v : nbe.V} {lid sp : U32} {info : nbe.LocalInfo} {vs : List nbe.V} {c : Nat}
    (hsv : R.slotVal v = some (.Neutral (.Local lid) sp))
    (hinfo : R.s.locals.val[lid.val]? = some info)
    (hhead : G.handles.val info.head = .dependent c)
    (hsp : SpineHandles R sp vs) :
    G.handles.val v = .dependent c := by
  rw [(h v (.Local lid) sp vs hsv hsp).1]
  simp only [headOrigin, hinfo, hhead]
  cases LocalOrigin.joinList (vs.map G.handles.val) <;> rfl

theorem NeuOriginOK.head_usable {G R} (h : NeuOriginOK G R)
    {v : nbe.V} {hd : nbe.Head} {sp : U32} {vs : List nbe.V}
    (hsv : R.slotVal v = some (.Neutral hd sp)) (hsp : SpineHandles R sp vs) :
    UsableBy (G.handles.val v) (headOrigin G R hd) := by
  intro Δ hΔ
  rw [(h v hd sp vs hsv hsp).1] at hΔ
  exact LocalOrigin.join_allows_left hΔ

theorem forall₂_valOrigin_eq {G G' R} (hg : GhostExtends G G' R) :
    ∀ {vs : List nbe.V} {args : List CVal}, List.Forall₂ (ReadsVal R) vs args →
      ∀ u ∈ vs, G'.handles.val u = G.handles.val u
  | [], [], .nil, _, h => nomatch h
  | x :: _, _ :: _, .cons ha hrest, u, hm => by
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hg.valOrigin ha
    · exact forall₂_valOrigin_eq hg hrest u hmem

/-! ### 4b. Key-Environment Pruning Caches (`KeyEnvCacheOK`) -/

/-- Exact bound-variable set entry for source term `e`: strictly increasing list of
de Bruijn indices matching `¬ Avoids W e i`. -/
def ExactVarsEntry (W : World) (e : U32) (vars : alloc.vec.Vec U32) : Prop :=
  vars.val.Pairwise (fun a b => a.val < b.val) ∧
  ∀ i : Nat, (∃ x ∈ vars.val, x.val = i) ↔ ¬ Avoids W e i

/-- Soundness invariant for `s.exact_vars`. -/
def ExactVarsOK (W : World) (R : Rd) : Prop :=
  ∀ e vars, (e, vars) ∈ R.s.exact_vars.contents.entries → ExactVarsEntry W e vars

/-- The sparse layout stores one capture inline and every other arity in the arena. -/
def FrameStorage (R : Rd) (node : Rd.EnvCore) (vs : List nbe.V) : Prop :=
  ((vs.length = 1 ∧ vs = [node.value] ∧ (R.slotVal node.value).isSome) ∨
       (vs.length ≠ 1 ∧ ∀ (k : Nat) (hk : k < vs.length),
         R.s.frame_values.val[node.frame_start.val + k]? = some (vs[k]'hk) ∧
         (R.slotVal (vs[k]'hk)).isSome))

/-- Physical captures and their exact origin, shared by both frame indexes. -/
def FrameEntry (G : Ghost) (R : Rd) (f : nbe.EnvId) : Prop :=
    ∃ (node : Rd.EnvCore) (σ : CEnv) (vs : List nbe.V),
      R.envAt f = some node ∧ EnvRep R f σ ∧
      node.frame_start ≠ nbe.NONE ∧ isDenseFrameWord node.frame_start = false ∧
      (node.len.val ≤ 64 ∧
        node.len = U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros node.presence)) ∧
      node.presence.val < 2 ^ node.len.val ∧
      vs.length = ((List.range 64).filter (node.presence.val.testBit ·)).length ∧
      FrameStorage R node vs ∧
      G.handles.env f = LocalOrigin.joinList (vs.map G.handles.val)

theorem FrameEntry.mono {G G' R R' f} (h : FrameEntry G R f)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : FrameEntry G' R' f := by
    obtain ⟨node, σ, vs, hnd, hrep, hfs, hdense, hlen, hlt, hvslen, hfv, hu⟩ := h
    have hmapEq : vs.map G'.handles.val = vs.map G.handles.val := by
      apply List.map_congr_left
      intro v hv
      rcases hfv with ⟨_, rfl, hvalSome⟩ | ⟨_, hfv⟩
      · simp only [List.mem_singleton] at hv; subst hv
        obtain ⟨x, hx0⟩ := Option.isSome_iff_exists.mp hvalSome
        exact hg.vals _ x hx0
      · obtain ⟨k, hkLt, hkv⟩ := List.getElem_of_mem hv
        subst hkv
        obtain ⟨x, hx0⟩ := Option.isSome_iff_exists.mp (hfv k hkLt).2
        exact hg.vals _ x hx0
    refine ⟨node, σ, vs, hx.envs _ _ hnd, hrep.mono hx, hfs, hdense, hlen, hlt, hvslen, ?_, ?_⟩
    · rcases hfv with ⟨h1, h2, hvalSome⟩ | ⟨hne1, hfv⟩
      · obtain ⟨x, hx0⟩ := Option.isSome_iff_exists.mp hvalSome
        exact .inl ⟨h1, h2, by simp [hx.vals _ x hx0]⟩
      · refine .inr ⟨hne1, fun k hkLt => ?_⟩
        obtain ⟨h1, h2⟩ := hfv k hkLt
        obtain ⟨x, hx0⟩ := Option.isSome_iff_exists.mp h2
        exact ⟨hx.frame_values _ _ h1, by simp [hx.vals _ x hx0]⟩
    · rw [hmapEq, hg.envOrigin hrep]; exact hu

/-- Soundness invariant for the interned pruned-frame index. -/
def FrameIdsOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (f : nbe.EnvId), EnvIndexHas R.s.frame_ids f → FrameEntry G R f

/-- Soundness invariant for the per-node 1-entry pruning cache (`nd.pruned`) and the
direct-mapped overflow cache (`s.pruned_cache`). -/
def PrunedCacheOK (G : Ghost) (R : Rd) : Prop :=
  (∀ (env1 : nbe.EnvId) (nd : nbe.EnvNode),
    R.s.envs.val[env1.val]? = some nd →
    nd.pruned ≠ nbe.ROOT →
    ∃ (σ σ' : CEnv) (pnd : Rd.EnvCore),
      EnvRep R env1 σ ∧ EnvRep R nd.pruned σ' ∧ R.envAt nd.pruned = some pnd ∧
      pnd.frame_start ≠ nbe.NONE ∧ isDenseFrameWord pnd.frame_start = false ∧
      pnd.len.val ≤ 64 ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ i, i < 64 → pnd.presence.val.testBit i = true → σ'.cell i = σ.cell i) ∧
      UsableBy (G.handles.env env1) (G.handles.env nd.pruned)) ∧
  (∀ (sl : nbe.PrunedSlot),
    sl ∈ R.s.pruned_cache.slots.val →
    (sl.pruned = nbe.ROOT → sl.env = nbe.ROOT) ∧
    (sl.pruned ≠ nbe.ROOT →
      ∃ (σ σ' : CEnv) (pnd : Rd.EnvCore),
        EnvRep R sl.env σ ∧ EnvRep R sl.pruned σ' ∧ R.envAt sl.pruned = some pnd ∧
        pnd.frame_start ≠ nbe.NONE ∧ isDenseFrameWord pnd.frame_start = false ∧
        pnd.len.val ≤ 64 ∧
        σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
        (∀ i, i < 64 → pnd.presence.val.testBit i = true → σ'.cell i = σ.cell i) ∧
        UsableBy (G.handles.env sl.env) (G.handles.env sl.pruned)))

/-- The canonical environment contains exactly the captured cells. -/
def SparseEntry (G : Ghost) (R : Rd) (subst : U32) (values : alloc.vec.Vec (U32 × nbe.V))
    (canonical : nbe.EnvId) : Prop :=
    ∃ (fo : Option (Assign → Assign)) (σ' : CEnv),
      R.SubstOptReads subst fo ∧ EnvRep R canonical σ' ∧
      σ'.substOpt = fo ∧
      (∀ p ∈ values.val, ∃ a, ReadsVal R p.2 a ∧ σ'.cell p.1.val = some a) ∧
      (∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal R p.2 a) ∧
      UsableBy (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2)))
        (G.handles.env canonical)

theorem SparseEntry.mono {G G' R R' subst values canonical} (h : SparseEntry G R subst values canonical)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : SparseEntry G' R' subst values canonical := by
    obtain ⟨fo, σ', hsub, hrep, hso, hall, hcell, hu⟩ := h
    have hmapEq : values.val.map (fun p => G'.handles.val p.2) =
        values.val.map (fun p => G.handles.val p.2) := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨a, ha, _⟩ := hall p hp
      exact hg.valOrigin ha
    refine ⟨fo, σ', hx.substOpt hsub, hrep.mono hx, hso,
      fun p hp => let ⟨a, ha, hc⟩ := hall p hp; ⟨a, ha.mono hx, hc⟩,
      fun i a hc => let ⟨p, hp, hi, ha⟩ := hcell i a hc; ⟨p, hp, hi, ha.mono hx⟩,
      by rw [hmapEq, hg.envOrigin hrep]; exact hu⟩

/-- Soundness invariant for canonical sparse-environment deduplication (`s.sparse_envs`). -/
def SparseEnvsOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (subst : U32) (values : alloc.vec.Vec (U32 × nbe.V)) (canonical : nbe.EnvId),
    ((subst, values), canonical) ∈ R.s.sparse_envs.contents.entries →
    SparseEntry G R subst values canonical

/-- Soundness invariant for the `(env, expr) ↦ keyEnv` sparse-key table (`s.sparse_keys`). -/
def SparseKeysOK (W : World) (G : Ghost) (R : Rd) : Prop :=
  ∀ (k : U64) (keyEnv : nbe.EnvId), TableHas R.s.sparse_keys k keyEnv →
    ∃ (env1 : nbe.EnvId) (e : U32) (σ σ' : CEnv),
      k.val = env1.val * 2 ^ 32 + e.val ∧
      EnvRep R env1 σ ∧ EnvRep R keyEnv σ' ∧
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      UsableBy (G.handles.env env1) (G.handles.env keyEnv)

/-- Structural invariant on terminating non-dense sparse frames (`len ≤ 64`): their `parent`
is a root node of length `0`, so `node.len - envs[node.parent].len = node.len`. -/
def SparseFrameParentOK (R : Rd) : Prop :=
  ∀ (e : nbe.EnvId) (nd : Rd.EnvCore),
    R.envAt e = some nd →
    nd.frame_start ≠ nbe.NONE →
    isDenseFrameWord nd.frame_start = false →
    nd.len.val ≤ 64 →
    ∃ pn, R.envAt nd.parent = some pn ∧ pn.len = 0#u32

/-- Bundled soundness invariant for all five `fast_key_env` pruning caches. -/
structure KeyEnvCacheOK (W : World) (G : Ghost) (R : Rd) : Prop where
  exactVars : ExactVarsOK W R
  frameIds : FrameIdsOK G R
  pruned : PrunedCacheOK G R
  sparseEnvs : SparseEnvsOK G R
  sparseKeys : SparseKeysOK W G R
  sparseFrameParent : SparseFrameParentOK R

theorem KeyEnvCacheOK.mono_with_exact {W G G'} {R R' : Rd}
    (hk : KeyEnvCacheOK W G R)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hexact : ExactVarsOK W R')
    (hfids : ∀ f, EnvIndexHas R'.s.frame_ids f → EnvIndexHas R.s.frame_ids f)
    (hpruned : ∀ (e0 : nbe.EnvId) (raw : nbe.EnvNode), R'.s.envs.val[e0.val]? = some raw →
      R.s.envs.val[e0.val]? = some raw ∨
      (raw.pruned = nbe.ROOT ∧
        (frameWord raw.link = nbe.NONE ∨ isDenseFrameWord (frameWord raw.link) = true)))
    (hprunedCache : ∀ sl, sl ∈ R'.s.pruned_cache.slots.val →
      (sl.env ≠ nbe.ROOT ∨ sl.pruned ≠ nbe.ROOT) → sl ∈ R.s.pruned_cache.slots.val)
    (hspEnvs : ∀ s vs c, ((s, vs), c) ∈ R'.s.sparse_envs.contents.entries →
      ((s, vs), c) ∈ R.s.sparse_envs.contents.entries)
    (hspKeys : ∀ k e, TableHas R'.s.sparse_keys k e → TableHas R.s.sparse_keys k e) :
    KeyEnvCacheOK W G' R' where
  exactVars := hexact
  frameIds f hf := (hk.frameIds f (hfids f hf)).mono hx hg
  pruned := ⟨fun env1 nd hget hne => by
    rcases hpruned env1 nd hget with hold | ⟨hp0, _⟩
    · obtain ⟨σ, σ', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hk.pruned.1 env1 nd hold hne
      exact ⟨σ, σ', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
        by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩
    · exact absurd hp0 hne,
    fun sl hsl =>
      ⟨fun hp0 => by
        by_contra hene
        exact (hk.pruned.2 sl (hprunedCache sl hsl (.inl hene))).1 hp0 |> hene,
       fun hpne => by
        obtain ⟨σ, σ', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          (hk.pruned.2 sl (hprunedCache sl hsl (.inr hpne))).2 hpne
        exact ⟨σ, σ', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
          by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩⟩⟩
  sparseEnvs subst values canonical hm :=
    (hk.sparseEnvs subst values canonical (hspEnvs _ _ _ hm)).mono hx hg
  sparseKeys k keyEnv htab := by
    obtain ⟨env1, e, σ, σ', hkVal, h1, h2, hag, hres, hu⟩ := hk.sparseKeys k keyEnv (hspKeys k keyEnv htab)
    exact ⟨env1, e, σ, σ', hkVal, h1.mono hx, h2.mono hx, hag, hres,
      by rw [hg.envOrigin h1, hg.envOrigin h2]; exact hu⟩
  sparseFrameParent e nd hnd hfs hnotDense hle64 := by
    simp only [Rd.envAt, Option.map_eq_some_iff] at hnd
    obtain ⟨raw, hraw, rfl⟩ := hnd
    rcases hpruned e raw hraw with hold | ⟨_, hnone | hdense⟩
    · obtain ⟨pn, hpn, hlen0⟩ := hk.sparseFrameParent e _ (by simp [Rd.envAt, hold]) hfs hnotDense hle64
      exact ⟨pn, hx.envs _ _ hpn, hlen0⟩
    · exact absurd hnone hfs
    · change isDenseFrameWord (frameWord raw.link) = false at hnotDense
      rw [hdense] at hnotDense; cases hnotDense

theorem KeyEnvCacheOK.mono {W G G'} {R R' : Rd}
    (hk : KeyEnvCacheOK W G R)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hexact : ∀ e vars, (e, vars) ∈ R'.s.exact_vars.contents.entries →
      (e, vars) ∈ R.s.exact_vars.contents.entries)
    (hfids : ∀ f, EnvIndexHas R'.s.frame_ids f → EnvIndexHas R.s.frame_ids f)
    (hpruned : ∀ (e0 : nbe.EnvId) (raw : nbe.EnvNode), R'.s.envs.val[e0.val]? = some raw →
      R.s.envs.val[e0.val]? = some raw ∨
      (raw.pruned = nbe.ROOT ∧
        (frameWord raw.link = nbe.NONE ∨ isDenseFrameWord (frameWord raw.link) = true)))
    (hprunedCache : ∀ sl, sl ∈ R'.s.pruned_cache.slots.val →
      (sl.env ≠ nbe.ROOT ∨ sl.pruned ≠ nbe.ROOT) → sl ∈ R.s.pruned_cache.slots.val)
    (hspEnvs : ∀ s vs c, ((s, vs), c) ∈ R'.s.sparse_envs.contents.entries →
      ((s, vs), c) ∈ R.s.sparse_envs.contents.entries)
    (hspKeys : ∀ k e, TableHas R'.s.sparse_keys k e → TableHas R.s.sparse_keys k e) :
    KeyEnvCacheOK W G' R' :=
  hk.mono_with_exact hx hg (fun e vars hm => hk.exactVars e vars (hexact e vars hm))
    hfids hpruned hprunedCache hspEnvs hspKeys

theorem KeyEnvCacheOK.mono_same {W G G'} {R R' : Rd}
    (hk : KeyEnvCacheOK W G R)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hexact : R'.s.exact_vars = R.s.exact_vars)
    (hfids : R'.s.frame_ids = R.s.frame_ids)
    (henvs : R'.s.envs = R.s.envs)
    (hprunedCache : R'.s.pruned_cache = R.s.pruned_cache)
    (hspEnvs : R'.s.sparse_envs = R.s.sparse_envs)
    (hspKeys : R'.s.sparse_keys = R.s.sparse_keys) :
    KeyEnvCacheOK W G' R' :=
  hk.mono hx hg
    (fun _ _ h => hexact ▸ h)
    (fun _ h => hfids ▸ h)
    (fun _ _ h => .inl (henvs ▸ h))
    (fun _ h _ => hprunedCache ▸ h)
    (fun _ _ _ h => hspEnvs ▸ h)
    (fun _ _ h => hspKeys ▸ h)

/-- Every cached level equality result in `R.s.level_eqs` is sound for `true` and complete
against `0#u32` (level zero) for `false`. -/
def LevelEqsOK (R : Rd) : Prop :=
  ∀ (a b : U32) (r : Bool), ((a, b), r) ∈ R.s.level_eqs.contents.entries →
    ∃ u v, R.LvlReads a u ∧ R.LvlReads b v ∧
      (r = true → u = v) ∧ (r = false → (a = 0#u32 ∨ b = 0#u32) → u ≠ v)

theorem LevelEqsOK.mono {R R' : Rd} (h : LevelEqsOK R) (hx : StoreExtends R R')
    (hsub : ∀ a b r, ((a, b), r) ∈ R'.s.level_eqs.contents.entries →
      ((a, b), r) ∈ R.s.level_eqs.contents.entries) : LevelEqsOK R' := by
  intro a b r hm
  obtain ⟨u, v, hu, hv, ht, hf⟩ := h a b r (hsub a b r hm)
  exact ⟨u, v, hx.lvl hu, hx.lvl hv, ht, hf⟩

/-- Every cached substitution root index in `R.s.subst_ids` resolves to a valid `nbe.Subst`
entry matching the packed declaration's `params` and `levels`. -/
def SubstIdsOK (W : World) (R : Rd) : Prop :=
  ∀ (k : U64) (s1 : U32), TableHas R.s.subst_ids k s1 →
    ∃ (n : U32) (ls : nbe.List) (d : DeclInfo) (sb : nbe.Subst),
      k.val = n.val * 2 ^ 32 + ls.val ∧
      s1 ≠ nbe.NONE ∧
      W.decl n = some d ∧
      R.s.substs.val[s1.val]? = some sb ∧
      sb.params.val = d.params ∧
      sb.levels = ls

theorem SubstIdsOK.mono {W : World} {R R' : Rd} (h : SubstIdsOK W R) (hx : StoreExtends R R')
    (hsub : ∀ k s1, TableHas R'.s.subst_ids k s1 → TableHas R.s.subst_ids k s1) :
    SubstIdsOK W R' := by
  intro k s1 hk
  obtain ⟨n, ls, d, sb, hkVal, hne, hd, hsb, hp, hl⟩ := h k s1 (hsub k s1 hk)
  exact ⟨n, ls, d, sb, hkVal, hne, hd, hx.substs _ _ hsb, hp, hl⟩

/-! ### 5. The Store Cache Invariant `CacheOK` (Pin `9f5a5d8b4d`) -/

/-- Full store cache soundness invariant for pin `9f5a5d8b4d`'s `nbe.Store`:
- `propVal`, `whnf` & `domain` (`whnf_or_domain`), `red` (without `StuckSlot`),
- `props` covering BOTH polarities (`true` and `false`),
- `eval`, `consts`, `types`, `checked`, `infer`, `constTypes`, `unfolded`, `equal`,
  `insts`,
- allocation / interning / level / environment tables (`sorts`, `vars`, `heads`,
  `literals`, `natIds`, `listTables`, `imported`, `constLists`, `substLevels`,
  `substLists`, `extended`, `envChain`, `substRoots`, `scopes`, `lists0`, `spines0`). -/
structure CacheOK (W : World) (G : Ghost) (R : Rd) : Prop where
  propVal : R.s.prop_val ≠ nbe.UNUSED →
    ReadsVal R R.s.prop_val (.sort Lvl.zero) ∧ G.handles.val R.s.prop_val = .independent
  whnf : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot → slot.whnfMemo ≠ nbe.NONE →
    ∃ a b, ReadsVal R v a ∧ ReadsVal R slot.whnfMemo b ∧
      ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val slot.whnfMemo) ∧
      Evidence W G.locals (G.handles.val v) (.whnf a b)
  domain : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot → slot.domainMemo ≠ nbe.NONE →
    ∃ a D, ReadsVal R v a ∧ ReadsVal R slot.domainMemo D ∧
      ScopedBy a.Below D ∧ UsableBy (G.handles.val v) (G.handles.val slot.domainMemo) ∧
      Evidence W G.locals (G.handles.val v) (.dom a D)
  red : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot →
    slot.red ≠ nbe.NONE → slot.red ≠ STUCK_VAL →
    ∃ a b, ReadsVal R v a ∧ ReadsVal R slot.red b ∧
      ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val slot.red) ∧
      Evidence W G.locals (G.handles.val v) (.step a b)
  props : ∀ (v : nbe.V) (b : Bool), (v, b) ∈ R.s.props.contents.entries →
    ∃ a, ReadsVal R v a ∧ Evidence W G.locals (G.handles.val v) (.isProp a b)
  eval : ∀ (k : U64) (v : nbe.V), TableHas R.s.eval k v →
    ∃ (env : nbe.EnvId) (e : U32) (σ : CEnv) (a : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R v a ∧
      ScopedBy σ.Below a ∧ UsableBy (G.handles.env env) (G.handles.val v) ∧
      Evidence W G.locals (G.handles.env env) (.eval σ e a)
  consts : ∀ (k : U64) (v : nbe.V), TableHas R.s.consts k v →
    ∃ (s : U32) (e : U32) (f : Assign → Assign) (a : CVal),
      k.val = s.val * 2 ^ 32 + e.val ∧ R.SubstReads s f ∧ ReadsVal R v a ∧
      Closed a ∧ G.handles.val v = .independent ∧
      ∀ σ, σ.subst = f → Evidence W G.locals .independent (.eval σ e a)
  types : ∀ (v t : nbe.V), (v, t) ∈ R.s.types.contents.entries →
    ∃ a τ, ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
      UsableBy (G.handles.val v) (G.handles.val t) ∧
      Evidence W G.locals (G.handles.val v) (.vtype .io a τ)
  checked : ∀ (k : U64) (t : nbe.V), TableHas R.s.checked k t →
    ∃ (sc : U32) (v : nbe.V) (a τ : CVal),
      k.val = v.val * 2 ^ 32 + sc.val ∧ ReadsVal R v a ∧ ReadsVal R t τ ∧
      ScopedBy a.Below τ ∧ UsableBy (G.handles.val v) (G.handles.val t) ∧
      ScopedEvidence W G (G.handles.val v) sc.val (.vtype .full a τ)
  infer : ∀ (k : U64) (entry : nbe.V × U32), TableHas R.s.infer k entry →
    ∃ (env : nbe.EnvId) (e : U32) (σ : CEnv) (τ : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R entry.1 τ ∧
      ScopedBy σ.Below τ ∧ UsableBy (G.handles.env env) (G.handles.val entry.1) ∧
      InferEvidence W G (G.handles.env env) entry.2.val σ e τ
  constTypes : ∀ (n : U32) (l : nbe.List) (t : nbe.V), ((n, l), t) ∈ R.s.const_types.contents.entries →
    ∃ us τ, R.LvlsReads l us ∧ ReadsVal R t τ ∧ Closed τ ∧
      G.handles.val t = .independent ∧ Evidence W G.locals .independent (.constType n us τ)
  unfolded : ∀ (n : U32) (l : nbe.List) (v : nbe.V), ((n, l), v) ∈ R.s.unfolded.contents.entries →
    ∃ us d val hints a σ₀, R.LvlsReads l us ∧ W.decl n = some d ∧
      d.kind = .Definition val hints ∧ d.Safe ∧ d.params.length = us.length ∧
      ReadsVal R v a ∧ Closed a ∧ G.handles.val v = .independent ∧
      σ₀.IsRoot d.params us ∧ Evidence W G.locals .independent (.eval σ₀ val a)
  equal : ∀ (idx : Nat) (tbl : table.Table Unit), R.s.equal.val[idx]? = some tbl →
    ∀ (k : U64) (u : Unit), TableHas tbl k u →
      ∃ (x y : nbe.V) (a b : CVal), k.val = x.val * 2 ^ 32 + y.val ∧ ReadsVal R x a ∧ ReadsVal R y b ∧
        ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b
  insts : ∀ (k : U64) (v : nbe.V), LossyHas R.s.insts k v →
    ∃ (p a : nbe.V) (vp va vr : CVal), k.val = p.val * 2 ^ 32 + a.val ∧
      ReadsVal R p vp ∧ ReadsVal R a va ∧ ReadsVal R v vr ∧
      ScopedBy (fun lvl => vp.Below lvl ∧ va.Below lvl) vr ∧
      UsableBy ((G.handles.val p).join (G.handles.val a)) (G.handles.val v) ∧
      Evidence W G.locals ((G.handles.val p).join (G.handles.val a)) (.inst vp va vr)
  sorts : SortTableOK R
  sortsOrigin : ∀ (k : U64) (v : nbe.V), TableHas R.s.sorts k v → G.handles.val v = .independent
  vars : VarsTableOK R
  varsOrigin : ∀ (k : U64) (v : nbe.V), TableHas R.s.vars k v →
    ∃ (l : U32) (ty : nbe.V), k.val = l.val * 2 ^ 32 + ty.val ∧
      (R.slotVal v).isSome ∧ (R.slotVal ty).isSome ∧ UsableBy (G.handles.val ty) (G.handles.val v)
  heads : HeadsTableOK R
  headsOrigin : ∀ (k : U64) (v : nbe.V), TableHas R.s.heads k v →
    (R.slotVal v).isSome ∧ G.handles.val v = .independent
  literals : LiteralsOK W R
  literalsOrigin : ∀ (e : U32) (v : nbe.V), (e, v) ∈ R.s.literals.contents.entries →
    G.handles.val v = .independent
  natIds : NatIdsOK R
  natIdsOrigin : ∀ (b : alloc.sync.Arc num_bigint.biguint.BigUint) (v : nbe.V),
    (b, v) ∈ R.s.nat_ids.contents.entries → G.handles.val v = .independent
  listTables : ListTablesOK R
  imported : ImportedTableOK W R
  constLists : ConstListsTableOK W R
  constSubstLists : ConstSubstListsOK W R
  substLevels : SubstLevelsTableOK R
  substLists : SubstListsTableOK R
  extended : ExtendedOK R
  extendedOrigin : ∀ (e : nbe.EnvId), EnvIndexHas R.s.extended e →
    ∃ node, R.envAt e = some node ∧ (R.envAt node.parent).isSome ∧ (R.slotVal node.value).isSome ∧
      G.handles.env e = (G.handles.env node.parent).join (G.handles.val node.value)
  envChain : EnvChainOK R
  substRoots : SubstRootsOK R
  substRootsOrigin : G.handles.env nbe.ROOT = .independent ∧
    ∀ (idx : Nat) (sb : nbe.Subst), R.s.substs.val[idx]? = some sb → G.handles.env sb.root = .independent
  scopes : ∀ (key : alloc.vec.Vec U32 × Bool × Bool) (sc : U32),
    (key, sc) ∈ R.s.scopes.contents.entries →
    G.scopes sc.val = some ⟨key.1.val, key.2.1, key.2.2⟩
  keyEnv : KeyEnvCacheOK W G R
  levelEqs : LevelEqsOK R
  substIds : SubstIdsOK W R
  lists0 : R.s.lists.val[0]? = some emptyU32Slice
  spines0 : R.s.spines.val[0]? = some { start := 0#u32, len := 0#u32 }

/-! ### 6. Generic `CacheOK` Transport & Targeted Update Lemmas -/

/-- Generic monotonicity transport for `CacheOK` across append-only store growth.
Allows overriding slot-level `whnf`/`domain`/`red` checks while transporting every
unchanged cache table in one call. -/
theorem CacheOK.of_growth_with_metadata {W : World} {G G' : Ghost} {R R' : Rd}
    (hc : CacheOK W G R)
    (hx : StoreExtends R R')
    (hg : GhostExtends G G' R)
    (hprop : R'.s.prop_val = R.s.prop_val)
    (hwhnf : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot → slot.whnfMemo ≠ nbe.NONE →
      ∃ a b, ReadsVal R' v a ∧ ReadsVal R' slot.whnfMemo b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val v) (G'.handles.val slot.whnfMemo) ∧
        Evidence W G'.locals (G'.handles.val v) (.whnf a b))
    (hdom : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot → slot.domainMemo ≠ nbe.NONE →
      ∃ a D, ReadsVal R' v a ∧ ReadsVal R' slot.domainMemo D ∧
        ScopedBy a.Below D ∧ UsableBy (G'.handles.val v) (G'.handles.val slot.domainMemo) ∧
        Evidence W G'.locals (G'.handles.val v) (.dom a D))
    (hred : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot →
      slot.red ≠ nbe.NONE → slot.red ≠ STUCK_VAL →
      ∃ a b, ReadsVal R' v a ∧ ReadsVal R' slot.red b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val v) (G'.handles.val slot.red) ∧
        Evidence W G'.locals (G'.handles.val v) (.step a b))
    (hprops : R'.s.props = R.s.props)
    (heval : ∀ k v, TableHas R'.s.eval k v → TableHas R.s.eval k v)
    (hconsts : ∀ k v, TableHas R'.s.consts k v → TableHas R.s.consts k v)
    (htypes : R'.s.types = R.s.types)
    (hchecked : ∀ k t, TableHas R'.s.checked k t → TableHas R.s.checked k t)
    (hinfer : ∀ k e, TableHas R'.s.infer k e → TableHas R.s.infer k e)
    (hct : R'.s.const_types = R.s.const_types)
    (hunf : R'.s.unfolded = R.s.unfolded)
    (heq : R'.s.equal = R.s.equal)
    (hinsts : ∀ k v, LossyHas R'.s.insts k v → LossyHas R.s.insts k v)
    (hsorts : SortTableOK R' ∧ ∀ k v, TableHas R'.s.sorts k v → G'.handles.val v = .independent)
    (hvars : VarsTableOK R' ∧ ∀ (k : U64) (v : nbe.V), TableHas R'.s.vars k v →
      ∃ (l : U32) (ty : nbe.V), k.val = l.val * 2 ^ 32 + ty.val ∧
        (R'.slotVal v).isSome ∧ (R'.slotVal ty).isSome ∧ UsableBy (G'.handles.val ty) (G'.handles.val v))
    (hheads : HeadsTableOK R' ∧ ∀ k v, TableHas R'.s.heads k v →
      (R'.slotVal v).isSome ∧ G'.handles.val v = .independent)
    (hlits : LiteralsOK W R' ∧ ∀ e v, (e, v) ∈ R'.s.literals.contents.entries →
      G'.handles.val v = .independent)
    (hnats : NatIdsOK R' ∧ ∀ b v, (b, v) ∈ R'.s.nat_ids.contents.entries →
      G'.handles.val v = .independent)
    (hlists : ListTablesOK R')
    (himp : ImportedTableOK W R')
    (hclists : ConstListsTableOK W R')
    (hcslists : ConstSubstListsOK W R')
    (hslev : SubstLevelsTableOK R')
    (hslist : SubstListsTableOK R')
    (hext : ExtendedOK R' ∧ ∀ (e : nbe.EnvId), EnvIndexHas R'.s.extended e →
      ∃ node, R'.envAt e = some node ∧ (R'.envAt node.parent).isSome ∧ (R'.slotVal node.value).isSome ∧
        G'.handles.env e = (G'.handles.env node.parent).join (G'.handles.val node.value))
    (hchain : EnvChainOK R')
    (hsroots : SubstRootsOK R' ∧ G'.handles.env nbe.ROOT = .independent ∧
      ∀ (idx : Nat) (sb : nbe.Subst), R'.s.substs.val[idx]? = some sb → G'.handles.env sb.root = .independent)
    (hscopes : ∀ (key : alloc.vec.Vec U32 × Bool × Bool) (sc : U32),
      (key, sc) ∈ R'.s.scopes.contents.entries →
      G'.scopes sc.val = some ⟨key.1.val, key.2.1, key.2.2⟩)
    (hkeyEnv : KeyEnvCacheOK W G' R')
    (hleq : LevelEqsOK R')
    (hsids : SubstIdsOK W R') :
    CacheOK W G' R' where
  propVal hne := by
    rw [hprop] at hne ⊢
    obtain ⟨hr, ho⟩ := hc.propVal hne
    exact ⟨hr.mono hx, (hg.valOrigin hr).trans ho⟩
  whnf := hwhnf
  domain := hdom
  red := hred
  props v b hlk := by
    rw [hprops] at hlk
    obtain ⟨a, ha, hev⟩ := hc.props v b hlk
    exact ⟨a, ha.mono hx, by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩
  eval k v hk := by
    obtain ⟨env, e, σ, a, hkVal, henv, ha, hsc, hu, hev⟩ := hc.eval k v (heval k v hk)
    exact ⟨env, e, σ, a, hkVal, henv.mono hx, ha.mono hx, hsc,
      by rw [hg.envOrigin henv, hg.valOrigin ha]; exact hu,
      by rw [hg.envOrigin henv]; exact Evidence.mono_locals hg.locals hev⟩
  consts k v hk := by
    obtain ⟨s, e, f, a, hkVal, hsub, ha, hcl, ho, hev⟩ := hc.consts k v (hconsts k v hk)
    exact ⟨s, e, f, a, hkVal, hx.subst hsub, ha.mono hx, hcl,
      (hg.valOrigin ha).trans ho, fun σ hσ => Evidence.mono_locals hg.locals (hev σ hσ)⟩
  types v t hlk := by
    rw [htypes] at hlk
    obtain ⟨a, τ, ha, hτ, hsc, hu, hev⟩ := hc.types v t hlk
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hsc,
      by rw [hg.valOrigin ha, hg.valOrigin hτ]; exact hu,
      by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩
  checked k t hk := by
    obtain ⟨sc, v, a, τ, hkVal, ha, hτ, hsc, hu, hev⟩ := hc.checked k t (hchecked k t hk)
    exact ⟨sc, v, a, τ, hkVal, ha.mono hx, hτ.mono hx, hsc,
      by rw [hg.valOrigin ha, hg.valOrigin hτ]; exact hu,
      by rw [hg.valOrigin ha]; exact hev.mono hg.locals hg.scopes⟩
  infer k entry hk := by
    obtain ⟨env, e, σ, τ, hkVal, henv, hτ, hsc, hu, hev⟩ := hc.infer k entry (hinfer k entry hk)
    exact ⟨env, e, σ, τ, hkVal, henv.mono hx, hτ.mono hx, hsc,
      by rw [hg.envOrigin henv, hg.valOrigin hτ]; exact hu,
      by rw [hg.envOrigin henv]; exact hev.mono hg.locals hg.scopes⟩
  constTypes n l t hlk := by
    rw [hct] at hlk
    obtain ⟨us, τ, hl, hτ, hcl, ho, hev⟩ := hc.constTypes n l t hlk
    exact ⟨us, τ, hx.lvls hl, hτ.mono hx, hcl,
      (hg.valOrigin hτ).trans ho, Evidence.mono_locals hg.locals hev⟩
  unfolded n l v hlk := by
    rw [hunf] at hlk
    obtain ⟨us, d, val, hints, a, σ₀, hl, hd, hk, hsafe, hlen, ha, hcl, ho, hroot, hev⟩ := hc.unfolded n l v hlk
    exact ⟨us, d, val, hints, a, σ₀, hx.lvls hl, hd, hk, hsafe, hlen, ha.mono hx, hcl,
      (hg.valOrigin ha).trans ho, hroot, Evidence.mono_locals hg.locals hev⟩
  equal idx tbl htbl k u hk := by
    rw [heq] at htbl
    obtain ⟨x, y, a, b, hkVal, ha, hb, hev⟩ := hc.equal idx tbl htbl k u hk
    exact ⟨x, y, a, b, hkVal, ha.mono hx, hb.mono hx,
      by rw [hg.valOrigin ha, hg.valOrigin hb]; exact ConversionEvidence.mono_locals hg.locals hev⟩
  insts k v hk := by
    obtain ⟨p, a, vp, va, vr, hkVal, hp, ha, hr, hsc, hu, hev⟩ := hc.insts k v (hinsts k v hk)
    exact ⟨p, a, vp, va, vr, hkVal, hp.mono hx, ha.mono hx, hr.mono hx, hsc,
      by rw [hg.valOrigin hp, hg.valOrigin ha, hg.valOrigin hr]; exact hu,
      by rw [hg.valOrigin hp, hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩
  sorts := hsorts.1
  sortsOrigin := hsorts.2
  vars := hvars.1
  varsOrigin := hvars.2
  heads := hheads.1
  headsOrigin := hheads.2
  literals := hlits.1
  literalsOrigin := hlits.2
  natIds := hnats.1
  natIdsOrigin := hnats.2
  listTables := hlists
  imported := himp
  constLists := hclists
  constSubstLists := hcslists
  substLevels := hslev
  substLists := hslist
  extended := hext.1
  extendedOrigin := hext.2
  envChain := hchain
  substRoots := hsroots.1
  substRootsOrigin := hsroots.2
  scopes := hscopes
  keyEnv := hkeyEnv
  levelEqs := hleq
  substIds := hsids
  lists0 := hx.lists _ _ hc.lists0
  spines0 := hx.spines _ _ hc.spines0

theorem CacheOK.of_growth {W : World} {G G' : Ghost} {R R' : Rd}
    (hc : CacheOK W G R)
    (hx : StoreExtends R R')
    (hg : GhostExtends G G' R)
    (hprop : R'.s.prop_val = R.s.prop_val)
    (hwhnf : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot → slot.whnfMemo ≠ nbe.NONE →
      ∃ a b, ReadsVal R' v a ∧ ReadsVal R' slot.whnfMemo b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val v) (G'.handles.val slot.whnfMemo) ∧
        Evidence W G'.locals (G'.handles.val v) (.whnf a b))
    (hdom : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot → slot.domainMemo ≠ nbe.NONE →
      ∃ a D, ReadsVal R' v a ∧ ReadsVal R' slot.domainMemo D ∧
        ScopedBy a.Below D ∧ UsableBy (G'.handles.val v) (G'.handles.val slot.domainMemo) ∧
        Evidence W G'.locals (G'.handles.val v) (.dom a D))
    (hred : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot →
      slot.red ≠ nbe.NONE → slot.red ≠ STUCK_VAL →
      ∃ a b, ReadsVal R' v a ∧ ReadsVal R' slot.red b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val v) (G'.handles.val slot.red) ∧
        Evidence W G'.locals (G'.handles.val v) (.step a b))
    (hprops : R'.s.props = R.s.props)
    (heval : ∀ k v, TableHas R'.s.eval k v → TableHas R.s.eval k v)
    (hconsts : ∀ k v, TableHas R'.s.consts k v → TableHas R.s.consts k v)
    (htypes : R'.s.types = R.s.types)
    (hchecked : ∀ k t, TableHas R'.s.checked k t → TableHas R.s.checked k t)
    (hinfer : ∀ k e, TableHas R'.s.infer k e → TableHas R.s.infer k e)
    (hct : R'.s.const_types = R.s.const_types)
    (hunf : R'.s.unfolded = R.s.unfolded)
    (heq : R'.s.equal = R.s.equal)
    (hinsts : ∀ k v, LossyHas R'.s.insts k v → LossyHas R.s.insts k v)
    (hsorts : SortTableOK R' ∧ ∀ k v, TableHas R'.s.sorts k v → G'.handles.val v = .independent)
    (hvars : VarsTableOK R' ∧ ∀ (k : U64) (v : nbe.V), TableHas R'.s.vars k v →
      ∃ (l : U32) (ty : nbe.V), k.val = l.val * 2 ^ 32 + ty.val ∧
        (R'.slotVal v).isSome ∧ (R'.slotVal ty).isSome ∧ UsableBy (G'.handles.val ty) (G'.handles.val v))
    (hheads : HeadsTableOK R' ∧ ∀ k v, TableHas R'.s.heads k v →
      (R'.slotVal v).isSome ∧ G'.handles.val v = .independent)
    (hlits : LiteralsOK W R' ∧ ∀ e v, (e, v) ∈ R'.s.literals.contents.entries →
      G'.handles.val v = .independent)
    (hnats : NatIdsOK R' ∧ ∀ b v, (b, v) ∈ R'.s.nat_ids.contents.entries →
      G'.handles.val v = .independent)
    (hlists : ListTablesOK R')
    (himp : ImportedTableOK W R')
    (hclists : ConstListsTableOK W R')
    (hcslists : ConstSubstListsOK W R')
    (hslev : SubstLevelsTableOK R')
    (hslist : SubstListsTableOK R')
    (hext : ExtendedOK R' ∧ ∀ (e : nbe.EnvId), EnvIndexHas R'.s.extended e →
      ∃ node, R'.envAt e = some node ∧ (R'.envAt node.parent).isSome ∧ (R'.slotVal node.value).isSome ∧
        G'.handles.env e = (G'.handles.env node.parent).join (G'.handles.val node.value))
    (hchain : EnvChainOK R')
    (hsroots : SubstRootsOK R' ∧ G'.handles.env nbe.ROOT = .independent ∧
      ∀ (idx : Nat) (sb : nbe.Subst), R'.s.substs.val[idx]? = some sb → G'.handles.env sb.root = .independent)
    (hscopes : R'.s.scopes = R.s.scopes)
    (hkeyEnv : KeyEnvCacheOK W G' R')
    (hleq : R'.s.level_eqs = R.s.level_eqs)
    (hsids : SubstIdsOK W R') :
    CacheOK W G' R' :=
  hc.of_growth_with_metadata hx hg hprop hwhnf hdom hred hprops heval hconsts htypes hchecked
    hinfer hct hunf heq hinsts hsorts hvars hheads hlits hnats hlists himp hclists hcslists
    hslev hslist hext hchain hsroots
    (fun key sc hlk => hg.scopes _ _ (hc.scopes key sc (hscopes ▸ hlk))) hkeyEnv
    (hc.levelEqs.mono hx (fun _ _ _ hm => hleq ▸ hm)) hsids

theorem CacheOK.sortsOrigin_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hg : GhostExtends G G' R)
    (hsame : ∀ k v, TableHas R'.s.sorts k v → TableHas R.s.sorts k v) :
    ∀ k v, TableHas R'.s.sorts k v → G'.handles.val v = .independent := by
  intro k v hk
  have hk0 := hsame k v hk
  obtain ⟨_, _, hsw⟩ := hc.sorts k v hk0
  exact (hg.vals v _ hsw).trans (hc.sortsOrigin k v hk0)

theorem CacheOK.varsOrigin_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hsame : ∀ k v, TableHas R'.s.vars k v → TableHas R.s.vars k v) :
    ∀ (k : U64) (v : nbe.V), TableHas R'.s.vars k v →
      ∃ (l : U32) (ty : nbe.V), k.val = l.val * 2 ^ 32 + ty.val ∧
        (R'.slotVal v).isSome ∧ (R'.slotVal ty).isSome ∧ UsableBy (G'.handles.val ty) (G'.handles.val v) := by
  intro k v hk
  obtain ⟨l, ty, hkVal, hvS, htyS, hu⟩ := hc.varsOrigin k v (hsame k v hk)
  obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
  obtain ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp htyS
  exact ⟨l, ty, hkVal, by simp [hx.vals v xv hxv], by simp [hx.vals ty xt hxt],
    by rw [hg.vals ty xt hxt, hg.vals v xv hxv]; exact hu⟩

theorem CacheOK.headsOrigin_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hsame : ∀ k v, TableHas R'.s.heads k v → TableHas R.s.heads k v) :
    ∀ k v, TableHas R'.s.heads k v → (R'.slotVal v).isSome ∧ G'.handles.val v = .independent := by
  intro k v hk
  obtain ⟨hvS, ho⟩ := hc.headsOrigin k v (hsame k v hk)
  obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
  exact ⟨by simp [hx.vals v xv hxv], (hg.vals v xv hxv).trans ho⟩

theorem CacheOK.literalsOrigin_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hg : GhostExtends G G' R)
    (hsame : ∀ e v, (e, v) ∈ R'.s.literals.contents.entries → (e, v) ∈ R.s.literals.contents.entries) :
    ∀ e v, (e, v) ∈ R'.s.literals.contents.entries → G'.handles.val v = .independent := by
  intro e v hk
  have hk0 := hsame e v hk
  rcases hc.literals e v hk0 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩
  · exact (hg.valOrigin hr).trans (hc.literalsOrigin e v hk0)
  · exact (hg.valOrigin hr).trans (hc.literalsOrigin e v hk0)

theorem CacheOK.natIdsOrigin_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hg : GhostExtends G G' R)
    (hsame : ∀ b v, (b, v) ∈ R'.s.nat_ids.contents.entries → (b, v) ∈ R.s.nat_ids.contents.entries) :
    ∀ b v, (b, v) ∈ R'.s.nat_ids.contents.entries → G'.handles.val v = .independent := by
  intro b v hk
  have hk0 := hsame b v hk
  obtain ⟨_, hsw, _⟩ := hc.natIds b v hk0
  exact (hg.vals v _ hsw).trans (hc.natIdsOrigin b v hk0)

theorem CacheOK.extendedOrigin_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hsame : ∀ e, EnvIndexHas R'.s.extended e → EnvIndexHas R.s.extended e) :
    ∀ (e : nbe.EnvId), EnvIndexHas R'.s.extended e →
      ∃ node, R'.envAt e = some node ∧ (R'.envAt node.parent).isSome ∧ (R'.slotVal node.value).isSome ∧
        G'.handles.env e = (G'.handles.env node.parent).join (G'.handles.val node.value) := by
  intro e hk
  obtain ⟨node, hnd, hpS, hvS, hu⟩ := hc.extendedOrigin e (hsame e hk)
  obtain ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp hpS
  obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
  exact ⟨node, hx.envs e node hnd, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv],
    by rw [hg.envs _ xp hxp, hg.vals _ xv hxv, hg.envs e node hnd]; exact hu⟩

theorem CacheOK.substRoots_mono {W G G'} {R R' : Rd}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hsame : R'.s.substs = R.s.substs) :
    SubstRootsOK R' ∧ G'.handles.env nbe.ROOT = .independent ∧
      ∀ (idx : Nat) (sb : nbe.Subst), R'.s.substs.val[idx]? = some sb → G'.handles.env sb.root = .independent := by
  obtain ⟨⟨rn0, hrn0, h1, h2, h3⟩, hsr⟩ := hc.substRoots
  refine ⟨⟨⟨rn0, hx.envs _ _ hrn0, h1, h2, h3⟩, fun idx sb hsb => by
      rw [hsame] at hsb
      obtain ⟨rn, hrn, h1', h2', h3'⟩ := hsr idx sb hsb
      exact ⟨rn, hx.envs _ _ hrn, h1', h2', h3'⟩⟩,
    (hg.envs _ _ hrn0).trans hc.substRootsOrigin.1,
    fun idx sb hsb => by
      rw [hsame] at hsb
      obtain ⟨rn, hrn, _, _, _⟩ := hsr idx sb hsb
      exact (hg.envs _ _ hrn).trans (hc.substRootsOrigin.2 idx sb hsb)⟩

/-- Transport `CacheOK` when all read-arenas and non-cache interning tables are identical,
allowing overrides for `prop_val`, `props`, `eval`, or `consts` without unfolding `Reads`. -/
theorem CacheOK.of_cache_only {W G} {s s' : nbe.Store} {env : env.Environment}
    (hc : CacheOK W G ⟨s, env⟩)
    (hx : StoreExtends ⟨s, env⟩ ⟨s', env⟩)
    (hvals : s'.vals = s.vals)
    (htypes : s'.types = s.types) (hchecked : s'.checked = s.checked)
    (hinfer : s'.infer = s.infer) (hct : s'.const_types = s.const_types)
    (hunf : s'.unfolded = s.unfolded) (heq : s'.equal = s.equal)
    (hinsts : s'.insts = s.insts)
    (hsorts : s'.sorts = s.sorts) (hvars : s'.vars = s.vars) (hheads : s'.heads = s.heads)
    (hlits : s'.literals = s.literals) (hnats : s'.nat_ids = s.nat_ids)
    (hl1 : s'.list1 = s.list1) (hl2 : s'.list2 = s.list2) (hlids : s'.list_ids = s.list_ids)
    (himp : s'.imported = s.imported) (hclists : s'.const_lists = s.const_lists)
    (hcslists : ConstSubstListsOK W ⟨s', env⟩)
    (hslev : s'.subst_levels = s.subst_levels) (hslist : s'.subst_lists = s.subst_lists)
    (hext : s'.extended = s.extended) (henvs : s'.envs = s.envs)
    (hsubs : s'.substs = s.substs) (hscopes : s'.scopes = s.scopes)
    (hkeyEnv : KeyEnvCacheOK W G ⟨s', env⟩)
    (hpropVal : s'.prop_val ≠ nbe.UNUSED →
      ReadsVal ⟨s', env⟩ s'.prop_val (.sort Lvl.zero) ∧ G.handles.val s'.prop_val = .independent)
    (hprops : ∀ (v : nbe.V) (b : Bool), (v, b) ∈ s'.props.contents.entries →
      ∃ a, ReadsVal ⟨s', env⟩ v a ∧ Evidence W G.locals (G.handles.val v) (.isProp a b))
    (heval : ∀ (k : U64) (v : nbe.V), TableHas s'.eval k v →
      ∃ (envId : nbe.EnvId) (e : U32) (σ : CEnv) (a : CVal),
        k.val = envId.val * 2 ^ 32 + e.val ∧ EnvRep ⟨s', env⟩ envId σ ∧
        ReadsVal ⟨s', env⟩ v a ∧ ScopedBy σ.Below a ∧
        UsableBy (G.handles.env envId) (G.handles.val v) ∧
        Evidence W G.locals (G.handles.env envId) (.eval σ e a))
    (hconsts : ∀ (k : U64) (v : nbe.V), TableHas s'.consts k v →
      ∃ (sub e : U32) (f : Assign → Assign) (a : CVal),
        k.val = sub.val * 2 ^ 32 + e.val ∧ (⟨s', env⟩ : Rd).SubstReads sub f ∧
        ReadsVal ⟨s', env⟩ v a ∧ Closed a ∧ G.handles.val v = .independent ∧
        ∀ σ, σ.subst = f → Evidence W G.locals .independent (.eval σ e a))
    (hleq : s'.level_eqs = s.level_eqs := by rfl)
    (hsids : s'.subst_ids = s.subst_ids := by rfl) :
    CacheOK W G ⟨s', env⟩ where
  propVal := hpropVal
  whnf v slot hget hne := by
    rw [hvals] at hget
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hc.whnf v slot hget hne
    exact ⟨a, b, ha.mono hx, hb.mono hx, h1, h2, h3⟩
  domain v slot hget hne := by
    rw [hvals] at hget
    obtain ⟨a, D, ha, hD, h1, h2, h3⟩ := hc.domain v slot hget hne
    exact ⟨a, D, ha.mono hx, hD.mono hx, h1, h2, h3⟩
  red v slot hget hne hst := by
    rw [hvals] at hget
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hc.red v slot hget hne hst
    exact ⟨a, b, ha.mono hx, hb.mono hx, h1, h2, h3⟩
  props := hprops
  eval := heval
  consts := hconsts
  types v t hlk := by
    rw [htypes] at hlk
    obtain ⟨a, τ, ha, hτ, h1, h2, h3⟩ := hc.types v t hlk
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, h1, h2, h3⟩
  checked k t hk := by
    rw [hchecked] at hk
    obtain ⟨sc, v, a, τ, h0, ha, hτ, h1, h2, h3⟩ := hc.checked k t hk
    exact ⟨sc, v, a, τ, h0, ha.mono hx, hτ.mono hx, h1, h2, h3⟩
  infer k entry hk := by
    rw [hinfer] at hk
    obtain ⟨envId, e, σ, τ, h0, henv, hτ, h1, h2, h3⟩ := hc.infer k entry hk
    exact ⟨envId, e, σ, τ, h0, henv.mono hx, hτ.mono hx, h1, h2, h3⟩
  constTypes n l t hlk := by
    rw [hct] at hlk
    obtain ⟨us, τ, hl, hτ, h1, h2, h3⟩ := hc.constTypes n l t hlk
    exact ⟨us, τ, hx.lvls hl, hτ.mono hx, h1, h2, h3⟩
  unfolded n l v hlk := by
    rw [hunf] at hlk
    obtain ⟨us, d, val, hints, a, σ₀, hl, hd, hk, hsafe, hlen, ha, h1, h2, hroot, h3⟩ := hc.unfolded n l v hlk
    exact ⟨us, d, val, hints, a, σ₀, hx.lvls hl, hd, hk, hsafe, hlen, ha.mono hx, h1, h2, hroot, h3⟩
  equal idx tbl htbl k u hk := by
    rw [heq] at htbl
    obtain ⟨x, y, a, b, h0, ha, hb, h1⟩ := hc.equal idx tbl htbl k u hk
    exact ⟨x, y, a, b, h0, ha.mono hx, hb.mono hx, h1⟩
  insts k v hk := by
    rw [hinsts] at hk
    obtain ⟨p, a, vp, va, vr, h0, hp, ha, hr, h1, h2, h3⟩ := hc.insts k v hk
    exact ⟨p, a, vp, va, vr, h0, hp.mono hx, ha.mono hx, hr.mono hx, h1, h2, h3⟩
  sorts := hc.sorts.mono hx (fun _ _ hk => by rw [hsorts] at hk; exact hk)
  sortsOrigin k v hk := hc.sortsOrigin k v (by rw [hsorts] at hk; exact hk)
  vars := hc.vars.mono hx (fun _ _ hk => by rw [hvars] at hk; exact hk)
  varsOrigin k v hk := by
    obtain ⟨l, ty, hkVal, hvS, htyS, hu⟩ := hc.varsOrigin k v (by rw [hvars] at hk; exact hk)
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
    obtain ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp htyS
    exact ⟨l, ty, hkVal, by simp [hx.vals v xv hxv], by simp [hx.vals ty xt hxt], hu⟩
  heads := hc.heads.mono hx rfl (fun _ _ hk => by rw [hheads] at hk; exact hk)
  headsOrigin k v hk := by
    obtain ⟨hvS, ho⟩ := hc.headsOrigin k v (by rw [hheads] at hk; exact hk)
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
    exact ⟨by simp [hx.vals v xv hxv], ho⟩
  literals := hc.literals.mono hx (fun _ _ hk => by rw [hlits] at hk; exact hk)
  literalsOrigin e v hk := hc.literalsOrigin e v (by rw [hlits] at hk; exact hk)
  natIds := hc.natIds.mono hx (fun _ _ hk => by rw [hnats] at hk; exact hk)
  natIdsOrigin b v hk := hc.natIdsOrigin b v (by rw [hnats] at hk; exact hk)
  listTables := hc.listTables.mono hx
    (fun _ _ hk => by rw [hl1] at hk; exact hk)
    (fun _ _ hk => by rw [hl2] at hk; exact hk)
    (fun _ _ hk => by rw [hlids] at hk; exact hk)
  imported := hc.imported.mono hx himp
  constLists := hc.constLists.mono hx hclists
  constSubstLists := hcslists
  substLevels := hc.substLevels.mono hx hslev
  substLists := hc.substLists.mono hx hslist
  extended := hc.extended.mono hx (fun _ hk => by rw [hext] at hk; exact hk)
  extendedOrigin e hk := by
    rw [hext] at hk
    obtain ⟨node, hnd, hpS, hvS, hu⟩ := hc.extendedOrigin e hk
    obtain ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp hpS
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
    exact ⟨node, hx.envs e node hnd, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv], hu⟩
  envChain := hc.envChain.mono_same_envs henvs
  substRoots := by
    obtain ⟨hroot, hsr⟩ := hc.substRoots
    exact ⟨by obtain ⟨rn, hrn, h1, h2, h3⟩ := hroot; exact ⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩,
      fun idx sb hsb => by
        rw [hsubs] at hsb
        obtain ⟨rn, hrn, h1, h2, h3⟩ := hsr idx sb hsb
        exact ⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩⟩
  substRootsOrigin := ⟨hc.substRootsOrigin.1, fun idx sb hsb => by
    rw [hsubs] at hsb; exact hc.substRootsOrigin.2 idx sb hsb⟩
  scopes key sc hlk := by rw [hscopes] at hlk; exact hc.scopes key sc hlk
  keyEnv := hkeyEnv
  levelEqs := hc.levelEqs.mono hx (fun _ _ _ hm => hleq ▸ hm)
  substIds := hc.substIds.mono hx (fun _ _ hk => hsids ▸ hk)
  lists0 := hx.lists _ _ hc.lists0
  spines0 := hx.spines _ _ hc.spines0

/-- Setting `s.prop_val := v` when `v` reads as `Sort 0` with independent origin. -/
theorem CacheOK.setPropVal {W G} {s : nbe.Store} {env : env.Environment} {v : nbe.V}
    (hc : CacheOK W G ⟨s, env⟩)
    (hv : ReadsVal ⟨s, env⟩ v (.sort Lvl.zero))
    (ho : G.handles.val v = .independent) :
    CacheOK W G ⟨{ s with prop_val := v }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with prop_val := v }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (hc.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    (fun _ => ⟨hv.mono hx, ho⟩)
    (fun u b hlk => let ⟨a, ha, hev⟩ := hc.props u b hlk; ⟨a, ha.mono hx, hev⟩)
    (fun k u hk => let ⟨envId, e, σ, a, h0, henv, ha, h1, h2, h3⟩ := hc.eval k u hk
      ⟨envId, e, σ, a, h0, henv.mono hx, ha.mono hx, h1, h2, h3⟩)
    (fun k u hk => let ⟨sub, e, f, a, h0, hsub, ha, h1, h2, h3⟩ := hc.consts k u hk
      ⟨sub, e, f, a, h0, hx.subst hsub, ha.mono hx, h1, h2, h3⟩)

/-- Inserting a proven evaluation into `s.eval`. -/
theorem CacheOK.setEval {W G} {s : nbe.Store} {env : env.Environment}
    {t' : table.Table nbe.V} {k : U64} {envId : nbe.EnvId} {e : U32} {v : nbe.V}
    {σ : CEnv} {a : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' v', TableHas t' k' v' → (k' = k ∧ v' = v) ∨ TableHas s.eval k' v')
    (hkVal : k.val = envId.val * 2 ^ 32 + e.val)
    (henv : EnvRep ⟨s, env⟩ envId σ)
    (hv : ReadsVal ⟨s, env⟩ v a)
    (hsc : ScopedBy σ.Below a)
    (hu : UsableBy (G.handles.env envId) (G.handles.val v))
    (hev : Evidence W G.locals (G.handles.env envId) (.eval σ e a)) :
    CacheOK W G ⟨{ s with eval := t' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with eval := t' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (hc.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    (fun hne => let ⟨hr, ho⟩ := hc.propVal hne; ⟨hr.mono hx, ho⟩)
    (fun u b hlk => let ⟨a0, ha0, hev0⟩ := hc.props u b hlk; ⟨a0, ha0.mono hx, hev0⟩)
    (fun k' v' hk' => by
      rcases hins k' v' hk' with ⟨rfl, rfl⟩ | hold
      · exact ⟨envId, e, σ, a, hkVal, henv.mono hx, hv.mono hx, hsc, hu, hev⟩
      · obtain ⟨env0, e0, σ0, a0, h0, henv0, ha0, h1, h2, h3⟩ := hc.eval k' v' hold
        exact ⟨env0, e0, σ0, a0, h0, henv0.mono hx, ha0.mono hx, h1, h2, h3⟩)
    (fun k' u hk' => let ⟨sub, e0, f, a0, h0, hsub, ha0, h1, h2, h3⟩ := hc.consts k' u hk'
      ⟨sub, e0, f, a0, h0, hx.subst hsub, ha0.mono hx, h1, h2, h3⟩)

/-- Inserting a proven leaf constant/sort evaluation into `s.consts`. -/
theorem CacheOK.setConsts {W G} {s : nbe.Store} {env : env.Environment}
    {t' : table.Table nbe.V} {k : U64} {sub e : U32} {v : nbe.V}
    {f : Assign → Assign} {a : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' v', TableHas t' k' v' → (k' = k ∧ v' = v) ∨ TableHas s.consts k' v')
    (hkVal : k.val = sub.val * 2 ^ 32 + e.val)
    (hsub : (⟨s, env⟩ : Rd).SubstReads sub f)
    (hv : ReadsVal ⟨s, env⟩ v a)
    (hcl : Closed a)
    (ho : G.handles.val v = .independent)
    (hev : ∀ σ, σ.subst = f → Evidence W G.locals .independent (.eval σ e a)) :
    CacheOK W G ⟨{ s with consts := t' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with consts := t' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (hc.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    (fun hne => let ⟨hr, ho0⟩ := hc.propVal hne; ⟨hr.mono hx, ho0⟩)
    (fun u b hlk => let ⟨a0, ha0, hev0⟩ := hc.props u b hlk; ⟨a0, ha0.mono hx, hev0⟩)
    (fun k' u hk' => let ⟨env0, e0, σ0, a0, h0, henv0, ha0, h1, h2, h3⟩ := hc.eval k' u hk'
      ⟨env0, e0, σ0, a0, h0, henv0.mono hx, ha0.mono hx, h1, h2, h3⟩)
    (fun k' v' hk' => by
      rcases hins k' v' hk' with ⟨rfl, rfl⟩ | hold
      · exact ⟨sub, e, f, a, hkVal, hx.subst hsub, hv.mono hx, hcl, ho, hev⟩
      · obtain ⟨sub0, e0, f0, a0, h0, hsub0, ha0, h1, h2, h3⟩ := hc.consts k' v' hold
        exact ⟨sub0, e0, f0, a0, h0, hx.subst hsub0, ha0.mono hx, h1, h2, h3⟩)

/-- Writing a slot's `whnf_or_domain := w` preserves `StoreExtends`. -/
theorem StoreExtends.set_whnf {s : nbe.Store} {env : env.Environment}
    {i : Usize} {slot : nbe.Slot} {w : nbe.V}
    (hget : s.vals.val[i.val]? = some slot) :
    StoreExtends ⟨s, env⟩
      ⟨{ s with vals := s.vals.set i { slot with whnf_or_domain := w } }, env⟩ := by
  refine ⟨fun _ _ h => h, ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  intro v x hv
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq] at hv ⊢
  by_cases heq : v.val = i.val
  · rw [heq] at hv ⊢
    have hlt : i.val < s.vals.val.length := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.getElem?_set_self hlt]
    rw [hget] at hv
    exact hv
  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hv

/-- Writing a slot's `red := r` preserves `StoreExtends`. -/
theorem StoreExtends.set_red {s : nbe.Store} {env : env.Environment}
    {i : Usize} {slot : nbe.Slot} {r : U32}
    (hget : s.vals.val[i.val]? = some slot) :
    StoreExtends ⟨s, env⟩
      ⟨{ s with vals := s.vals.set i { slot with red := r } }, env⟩ := by
  refine ⟨fun _ _ h => h, ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  intro v x hv
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq] at hv ⊢
  by_cases heq : v.val = i.val
  · rw [heq] at hv ⊢
    have hlt : i.val < s.vals.val.length := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.getElem?_set_self hlt]
    rw [hget] at hv
    exact hv
  · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hv

/-- Stamping `whnf_or_domain := w` on a neutral slot `v` preserves `CacheOK`. -/
theorem CacheOK.setWhnf {W G} {s : nbe.Store} {env : env.Environment}
    {v w : nbe.V} {slot : nbe.Slot} {h : nbe.Head} {sp : U32} {a b : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hget : s.vals.val[v.val]? = some slot)
    (hneu : slot.val = .Neutral h sp)
    (ha : ReadsVal ⟨s, env⟩ v a)
    (hb : ReadsVal ⟨s, env⟩ w b)
    (hsc : ScopedBy a.Below b)
    (hu : UsableBy (G.handles.val v) (G.handles.val w))
    (hev : Evidence W G.locals (G.handles.val v) (.whnf a b)) :
    let i := UScalar.cast .Usize v
    CacheOK W G ⟨{ s with vals := s.vals.set i { slot with whnf_or_domain := w } }, env⟩ := by
  intro i
  have hiVal : i.val = v.val := cast_u32_usize_val v
  have hgetI : s.vals.val[i.val]? = some slot := hiVal ▸ hget
  have hx := StoreExtends.set_whnf (env := env) (w := w) hgetI
  have hlt : i.val < s.vals.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
  refine hc.of_growth hx (.refl _ _) rfl ?_ ?_ ?_ rfl
    (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h) rfl rfl rfl
    (fun _ _ h => h)
    ⟨hc.sorts.mono hx (fun _ _ h => h), hc.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.vars.mono hx (fun _ _ h => h), hc.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.heads.mono hx rfl (fun _ _ h => h), hc.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.literals.mono hx (fun _ _ h => h), hc.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.natIds.mono hx (fun _ _ h => h), hc.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    (hc.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
    (hc.imported.mono hx rfl) (hc.constLists.mono hx rfl)
    (hc.constSubstLists.mono hx (fun _ _ h => h))
    (hc.substLevels.mono hx rfl) (hc.substLists.mono hx rfl)
    ⟨hc.extended.mono hx (fun _ h => h), hc.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
    hc.envChain (hc.substRoots_mono hx (.refl _ _) rfl) rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    rfl (hc.substIds.mono hx (fun _ _ h => h))
  · intro u sl hgetU hne
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · have huv : u = v := UScalar.eq_of_val_eq (heq.trans hiVal)
      subst huv
      rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hm : ({ slot with whnf_or_domain := w } : nbe.Slot).whnfMemo = w := by
        simp [nbe.Slot.whnfMemo, hneu]
      rw [hm]
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.whnf u sl hgetU hne
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
  · intro u sl hgetU hne
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hm : ({ slot with whnf_or_domain := w } : nbe.Slot).domainMemo = nbe.NONE := by
        simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo, hneu]
      exact absurd hm hne
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, D0, ha0, hD0, h1, h2, h3⟩ := hc.domain u sl hgetU hne
      exact ⟨a0, D0, ha0.mono hx, hD0.mono hx, h1, h2, h3⟩
  · intro u sl hgetU hne hst
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hgetV : s.vals.val[u.val]? = some slot := by rw [heq]; exact hgetI
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.red u slot hgetV hne hst
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.red u sl hgetU hne hst
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩

/-- Stamping `red := r` on slot `v` (either `r = STUCK_VAL` or a proven step `b`) preserves `CacheOK`. -/
theorem CacheOK.setRed {W G} {s : nbe.Store} {env : env.Environment}
    {v : nbe.V} {r : U32} {slot : nbe.Slot}
    (hc : CacheOK W G ⟨s, env⟩)
    (hget : s.vals.val[v.val]? = some slot)
    (hr : r ≠ nbe.NONE → r ≠ STUCK_VAL →
      ∃ a b, ReadsVal ⟨s, env⟩ v a ∧ ReadsVal ⟨s, env⟩ r b ∧
        ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.step a b)) :
    let i := UScalar.cast .Usize v
    CacheOK W G ⟨{ s with vals := s.vals.set i { slot with red := r } }, env⟩ := by
  intro i
  have hiVal : i.val = v.val := cast_u32_usize_val v
  have hgetI : s.vals.val[i.val]? = some slot := hiVal ▸ hget
  have hx := StoreExtends.set_red (env := env) (r := r) hgetI
  have hlt : i.val < s.vals.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
  refine hc.of_growth hx (.refl _ _) rfl ?_ ?_ ?_ rfl
    (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h) rfl rfl rfl
    (fun _ _ h => h)
    ⟨hc.sorts.mono hx (fun _ _ h => h), hc.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.vars.mono hx (fun _ _ h => h), hc.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.heads.mono hx rfl (fun _ _ h => h), hc.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.literals.mono hx (fun _ _ h => h), hc.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.natIds.mono hx (fun _ _ h => h), hc.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    (hc.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
    (hc.imported.mono hx rfl) (hc.constLists.mono hx rfl)
    (hc.constSubstLists.mono hx (fun _ _ h => h))
    (hc.substLevels.mono hx rfl) (hc.substLists.mono hx rfl)
    ⟨hc.extended.mono hx (fun _ h => h), hc.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
    hc.envChain (hc.substRoots_mono hx (.refl _ _) rfl) rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    rfl (hc.substIds.mono hx (fun _ _ h => h))
  · intro u sl hgetU hne
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hgetV : s.vals.val[u.val]? = some slot := by rw [heq]; exact hgetI
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.whnf u slot hgetV hne
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.whnf u sl hgetU hne
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
  · intro u sl hgetU hne
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hgetV : s.vals.val[u.val]? = some slot := by rw [heq]; exact hgetI
      obtain ⟨a0, D0, ha0, hD0, h1, h2, h3⟩ := hc.domain u slot hgetV hne
      exact ⟨a0, D0, ha0.mono hx, hD0.mono hx, h1, h2, h3⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, D0, ha0, hD0, h1, h2, h3⟩ := hc.domain u sl hgetU hne
      exact ⟨a0, D0, ha0.mono hx, hD0.mono hx, h1, h2, h3⟩
  · intro u sl hgetU hne hst
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · have huv : u = v := UScalar.eq_of_val_eq (heq.trans hiVal)
      subst huv
      rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hr hne hst
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.red u sl hgetU hne hst
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩

/-- Inserting a proven proposition-ness verdict (`b = true` OR `b = false`) into `s.props`
preserves `CacheOK` cleanly for BOTH polarities. -/
theorem CacheOK.setProps {W G} {s : nbe.Store} {env : env.Environment}
    {m' : std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {v : nbe.V} {b : Bool} {a : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ v' b', (v', b') ∈ m'.contents.entries →
      (v' = v ∧ b' = b) ∨ (v', b') ∈ s.props.contents.entries)
    (ha : ReadsVal ⟨s, env⟩ v a)
    (hev : Evidence W G.locals (G.handles.val v) (.isProp a b)) :
    CacheOK W G ⟨{ s with props := m' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with props := m' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (hc.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    (fun hne => let ⟨hr, ho0⟩ := hc.propVal hne; ⟨hr.mono hx, ho0⟩)
    (fun v' b' hlk => by
      rcases hins v' b' hlk with ⟨rfl, rfl⟩ | hold
      · exact ⟨a, ha.mono hx, hev⟩
      · obtain ⟨a0, ha0, hev0⟩ := hc.props v' b' hold
        exact ⟨a0, ha0.mono hx, hev0⟩)
    (fun k' u hk' => let ⟨env0, e0, σ0, a0, h0, henv0, ha0, h1, h2, h3⟩ := hc.eval k' u hk'
      ⟨env0, e0, σ0, a0, h0, henv0.mono hx, ha0.mono hx, h1, h2, h3⟩)
    (fun k' u hk' => let ⟨sub0, e0, f0, a0, h0, hsub0, ha0, h1, h2, h3⟩ := hc.consts k' u hk'
      ⟨sub0, e0, f0, a0, h0, hx.subst hsub0, ha0.mono hx, h1, h2, h3⟩)



/-- Inserting a proven substituted constant level list into `s.const_subst_lists`. -/
theorem CacheOK.setConstSubstLists {W G} {s : nbe.Store} {env : env.Environment}
    {t' : table.Table nbe.List} {k : U64} {sub e : U32} {ls : nbe.List}
    {f : Assign → Assign} {n : U32} {us : expr_ast.universe_args.UniverseArgs} {usL : List Lvl}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' v', TableHas t' k' v' → (k' = k ∧ v' = ls) ∨ TableHas s.const_subst_lists k' v')
    (hkVal : k.val = sub.val * 2 ^ 32 + e.val)
    (hsub : (⟨s, env⟩ : Rd).SubstReads sub f)
    (hnode : W.node e = some (.Const n us))
    (hargs : W.args us = some usL)
    (hls : (⟨s, env⟩ : Rd).LvlsReads ls (usL.map (fun u φ => u (f φ)))) :
    CacheOK W G ⟨{ s with const_subst_lists := t' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with const_subst_lists := t' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (fun k' v' hk' => by
      rcases hins k' v' hk' with ⟨rfl, rfl⟩ | hold
      · exact ⟨sub, e, n, f, us, usL, hkVal, hx.subst hsub, hnode, hargs, hx.lvls hls⟩
      · obtain ⟨s0, e0, n0, f0, tus0, us0, h0, hsub0, hnd0, hargs0, hl0⟩ := hc.constSubstLists k' v' hold
        exact ⟨s0, e0, n0, f0, tus0, us0, h0, hx.subst hsub0, hnd0, hargs0, hx.lvls hl0⟩)
    rfl rfl rfl rfl rfl rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    (fun hne => let ⟨hr, ho0⟩ := hc.propVal hne; ⟨hr.mono hx, ho0⟩)
    (fun u b hlk => let ⟨a0, ha0, hev0⟩ := hc.props u b hlk; ⟨a0, ha0.mono hx, hev0⟩)
    (fun k' u hk' => let ⟨env0, e0, σ0, a0, h0, henv0, ha0, h1, h2, h3⟩ := hc.eval k' u hk'
      ⟨env0, e0, σ0, a0, h0, henv0.mono hx, ha0.mono hx, h1, h2, h3⟩)
    (fun k' u hk' => let ⟨sub0, e0, f0, a0, h0, hsub0, ha0, h1, h2, h3⟩ := hc.consts k' u hk'
      ⟨sub0, e0, f0, a0, h0, hx.subst hsub0, ha0.mono hx, h1, h2, h3⟩)

/-- A shared word on a non-neutral slot needs domain evidence exactly for binders. -/
theorem CacheOK.setNonNeutral {W G} {s : nbe.Store} {env : env.Environment}
    {v d : nbe.V} {slot : nbe.Slot}
    (hc : CacheOK W G ⟨s, env⟩)
    (hget : s.vals.val[v.val]? = some slot)
    (other : ∀ h sp, slot.val ≠ .Neutral h sp)
    (domain : slot.val.usesDomainMemo = true →
      ∃ a D, ReadsVal ⟨s, env⟩ v a ∧ ReadsVal ⟨s, env⟩ d D ∧ ScopedBy a.Below D ∧
        UsableBy (G.handles.val v) (G.handles.val d) ∧
        Evidence W G.locals (G.handles.val v) (.dom a D)) :
    let i := UScalar.cast .Usize v
    CacheOK W G ⟨{ s with vals := s.vals.set i { slot with whnf_or_domain := d } }, env⟩ := by
  intro i
  have hiVal : i.val = v.val := cast_u32_usize_val v
  have hgetI : s.vals.val[i.val]? = some slot := hiVal ▸ hget
  have hx := StoreExtends.set_whnf (env := env) (w := d) hgetI
  have hlt : i.val < s.vals.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
  refine hc.of_growth hx (.refl _ _) rfl ?_ ?_ ?_ rfl
    (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h) rfl rfl rfl
    (fun _ _ h => h)
    ⟨hc.sorts.mono hx (fun _ _ h => h), hc.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.vars.mono hx (fun _ _ h => h), hc.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.heads.mono hx rfl (fun _ _ h => h), hc.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.literals.mono hx (fun _ _ h => h), hc.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    ⟨hc.natIds.mono hx (fun _ _ h => h), hc.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
    (hc.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
    (hc.imported.mono hx rfl) (hc.constLists.mono hx rfl)
    (hc.constSubstLists.mono hx (fun _ _ h => h))
    (hc.substLevels.mono hx rfl) (hc.substLists.mono hx rfl)
    ⟨hc.extended.mono hx (fun _ h => h), hc.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
    hc.envChain (hc.substRoots_mono hx (.refl _ _) rfl) rfl
    (hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
    rfl (hc.substIds.mono hx (fun _ _ h => h))
  · intro u sl hgetU hne
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hm : ({ slot with whnf_or_domain := d } : nbe.Slot).whnfMemo = nbe.NONE := by
        cases hv : slot.val
        · exact False.elim (other _ _ hv)
        all_goals simp [nbe.Slot.whnfMemo]
      exact absurd hm hne
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.whnf u sl hgetU hne
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
  · intro u sl hgetU hne
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · have huv : u = v := UScalar.eq_of_val_eq (heq.trans hiVal)
      subst huv
      rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hdomSlot : slot.val.usesDomainMemo = true := by
        by_contra h
        exact hne (by simp [nbe.Slot.domainMemo, h])
      obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := domain hdomSlot
      have hm : ({ slot with whnf_or_domain := d } : nbe.Slot).domainMemo = d := by
        simp [nbe.Slot.domainMemo, hdomSlot]
      rw [hm]
      exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, D0, ha0, hD0, h1, h2, h3⟩ := hc.domain u sl hgetU hne
      exact ⟨a0, D0, ha0.mono hx, hD0.mono hx, h1, h2, h3⟩
  · intro u sl hgetU hne hst
    rw [alloc.vec.Vec.set_val_eq] at hgetU
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt] at hgetU; cases hgetU
      have hgetV : s.vals.val[u.val]? = some slot := by rw [heq]; exact hgetI
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.red u slot hgetV hne hst
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
      obtain ⟨a0, b0, ha0, hb0, h1, h2, h3⟩ := hc.red u sl hgetU hne hst
      exact ⟨a0, b0, ha0.mono hx, hb0.mono hx, h1, h2, h3⟩

/-- Transport `CacheOK` when all arenas and non-Batch-B tables are unchanged, allowing
updates to `types`, `const_types`, `insts`, or `level_eqs`. -/
theorem CacheOK.of_cache_batchB {W G} {s s' : nbe.Store} {env : env.Environment}
    (hc : CacheOK W G ⟨s, env⟩)
    (hx : StoreExtends ⟨s, env⟩ ⟨s', env⟩)
    (hprop : s'.prop_val = s.prop_val) (hvals : s'.vals = s.vals)
    (hprops : s'.props = s.props) (heval : s'.eval = s.eval) (hconsts : s'.consts = s.consts)
    (hchecked : s'.checked = s.checked) (hinfer : s'.infer = s.infer)
    (hunf : s'.unfolded = s.unfolded) (heq : s'.equal = s.equal)
    (hsorts : s'.sorts = s.sorts) (hvars : s'.vars = s.vars) (hheads : s'.heads = s.heads)
    (hlits : s'.literals = s.literals) (hnats : s'.nat_ids = s.nat_ids)
    (hl1 : s'.list1 = s.list1) (hl2 : s'.list2 = s.list2) (hlids : s'.list_ids = s.list_ids)
    (himp : s'.imported = s.imported) (hclists : s'.const_lists = s.const_lists)
    (hcslists : s'.const_subst_lists = s.const_subst_lists)
    (hslev : s'.subst_levels = s.subst_levels) (hslist : s'.subst_lists = s.subst_lists)
    (hext : s'.extended = s.extended) (henvs : s'.envs = s.envs)
    (hsubs : s'.substs = s.substs) (hscopes : s'.scopes = s.scopes)
    (hsids : s'.subst_ids = s.subst_ids)
    (hexact : s'.exact_vars = s.exact_vars) (hfids : s'.frame_ids = s.frame_ids)
    (hspEnvs : s'.sparse_envs = s.sparse_envs) (hspKeys : s'.sparse_keys = s.sparse_keys)
    (htypes : ∀ (v t : nbe.V), (v, t) ∈ s'.types.contents.entries →
      ∃ a τ, ReadsVal ⟨s', env⟩ v a ∧ ReadsVal ⟨s', env⟩ t τ ∧ ScopedBy a.Below τ ∧
        UsableBy (G.handles.val v) (G.handles.val t) ∧
        Evidence W G.locals (G.handles.val v) (.vtype .io a τ))
    (hct : ∀ (n : U32) (l : nbe.List) (t : nbe.V), ((n, l), t) ∈ s'.const_types.contents.entries →
      ∃ us τ, (⟨s', env⟩ : Rd).LvlsReads l us ∧ ReadsVal ⟨s', env⟩ t τ ∧ Closed τ ∧
        G.handles.val t = .independent ∧ Evidence W G.locals .independent (.constType n us τ))
    (hinsts : ∀ (k : U64) (v : nbe.V), LossyHas s'.insts k v →
      ∃ (p a : nbe.V) (vp va vr : CVal), k.val = p.val * 2 ^ 32 + a.val ∧
        ReadsVal ⟨s', env⟩ p vp ∧ ReadsVal ⟨s', env⟩ a va ∧ ReadsVal ⟨s', env⟩ v vr ∧
        ScopedBy (fun lvl => vp.Below lvl ∧ va.Below lvl) vr ∧
        UsableBy ((G.handles.val p).join (G.handles.val a)) (G.handles.val v) ∧
        Evidence W G.locals ((G.handles.val p).join (G.handles.val a)) (.inst vp va vr))
    (hleq : LevelEqsOK ⟨s', env⟩)
    (hprunedCache : s'.pruned_cache = s.pruned_cache := by rfl) :
    CacheOK W G ⟨s', env⟩ where
  propVal hne := by
    rw [hprop] at hne ⊢
    obtain ⟨hr, ho⟩ := hc.propVal hne
    exact ⟨hr.mono hx, ho⟩
  whnf v slot hget hne := by
    rw [hvals] at hget
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hc.whnf v slot hget hne
    exact ⟨a, b, ha.mono hx, hb.mono hx, h1, h2, h3⟩
  domain v slot hget hne := by
    rw [hvals] at hget
    obtain ⟨a, D, ha, hD, h1, h2, h3⟩ := hc.domain v slot hget hne
    exact ⟨a, D, ha.mono hx, hD.mono hx, h1, h2, h3⟩
  red v slot hget hne hst := by
    rw [hvals] at hget
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hc.red v slot hget hne hst
    exact ⟨a, b, ha.mono hx, hb.mono hx, h1, h2, h3⟩
  props v b hlk := by
    rw [hprops] at hlk
    obtain ⟨a, ha, hev⟩ := hc.props v b hlk
    exact ⟨a, ha.mono hx, hev⟩
  eval k v hk := by
    rw [heval] at hk
    obtain ⟨envId, e, σ, a, h0, henv, ha, h1, h2, h3⟩ := hc.eval k v hk
    exact ⟨envId, e, σ, a, h0, henv.mono hx, ha.mono hx, h1, h2, h3⟩
  consts k v hk := by
    rw [hconsts] at hk
    obtain ⟨sub, e, f, a, h0, hsub, ha, h1, h2, h3⟩ := hc.consts k v hk
    exact ⟨sub, e, f, a, h0, hx.subst hsub, ha.mono hx, h1, h2, h3⟩
  types := htypes
  checked k t hk := by
    rw [hchecked] at hk
    obtain ⟨sc, v, a, τ, h0, ha, hτ, h1, h2, h3⟩ := hc.checked k t hk
    exact ⟨sc, v, a, τ, h0, ha.mono hx, hτ.mono hx, h1, h2, h3⟩
  infer k entry hk := by
    rw [hinfer] at hk
    obtain ⟨envId, e, σ, τ, h0, henv, hτ, h1, h2, h3⟩ := hc.infer k entry hk
    exact ⟨envId, e, σ, τ, h0, henv.mono hx, hτ.mono hx, h1, h2, h3⟩
  constTypes := hct
  unfolded n l v hlk := by
    rw [hunf] at hlk
    obtain ⟨us, d, val, hints, a, σ₀, hl, hd, hk, hsafe, hlen, ha, h1, h2, hroot, h3⟩ := hc.unfolded n l v hlk
    exact ⟨us, d, val, hints, a, σ₀, hx.lvls hl, hd, hk, hsafe, hlen, ha.mono hx, h1, h2, hroot, h3⟩
  equal idx tbl htbl k u hk := by
    rw [heq] at htbl
    obtain ⟨x, y, a, b, h0, ha, hb, h1⟩ := hc.equal idx tbl htbl k u hk
    exact ⟨x, y, a, b, h0, ha.mono hx, hb.mono hx, h1⟩
  insts := hinsts
  sorts := hc.sorts.mono hx (fun _ _ hk => hsorts ▸ hk)
  sortsOrigin k v hk := hc.sortsOrigin k v (hsorts ▸ hk)
  vars := hc.vars.mono hx (fun _ _ hk => hvars ▸ hk)
  varsOrigin k v hk := by
    obtain ⟨l, ty, hkVal, hvS, htyS, hu⟩ := hc.varsOrigin k v (hvars ▸ hk)
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
    obtain ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp htyS
    exact ⟨l, ty, hkVal, by simp [hx.vals v xv hxv], by simp [hx.vals ty xt hxt], hu⟩
  heads := hc.heads.mono hx rfl (fun _ _ hk => hheads ▸ hk)
  headsOrigin k v hk := by
    obtain ⟨hvS, ho⟩ := hc.headsOrigin k v (hheads ▸ hk)
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
    exact ⟨by simp [hx.vals v xv hxv], ho⟩
  literals := hc.literals.mono hx (fun _ _ hk => hlits ▸ hk)
  literalsOrigin e v hk := hc.literalsOrigin e v (hlits ▸ hk)
  natIds := hc.natIds.mono hx (fun _ _ hk => hnats ▸ hk)
  natIdsOrigin b v hk := hc.natIdsOrigin b v (hnats ▸ hk)
  listTables := hc.listTables.mono hx (fun _ _ hk => hl1 ▸ hk) (fun _ _ hk => hl2 ▸ hk) (fun _ _ hk => hlids ▸ hk)
  imported := hc.imported.mono hx himp
  constLists := hc.constLists.mono hx hclists
  constSubstLists := hc.constSubstLists.mono hx (fun _ _ hk => hcslists ▸ hk)
  substLevels := hc.substLevels.mono hx hslev
  substLists := hc.substLists.mono hx hslist
  extended := hc.extended.mono hx (fun _ hk => hext ▸ hk)
  extendedOrigin e hk := by
    rw [hext] at hk
    obtain ⟨node, hnd, hpS, hvS, hu⟩ := hc.extendedOrigin e hk
    obtain ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp hpS
    obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
    exact ⟨node, hx.envs e node hnd, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv], hu⟩
  envChain := hc.envChain.mono_same_envs henvs
  substRoots := by
    obtain ⟨hroot, hsr⟩ := hc.substRoots
    exact ⟨by obtain ⟨rn, hrn, h1, h2, h3⟩ := hroot; exact ⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩,
      fun idx sb hsb => by
        rw [hsubs] at hsb
        obtain ⟨rn, hrn, h1, h2, h3⟩ := hsr idx sb hsb
        exact ⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩⟩
  substRootsOrigin := ⟨hc.substRootsOrigin.1, fun idx sb hsb => by
    rw [hsubs] at hsb; exact hc.substRootsOrigin.2 idx sb hsb⟩
  scopes key sc hlk := by rw [hscopes] at hlk; exact hc.scopes key sc hlk
  keyEnv := hc.keyEnv.mono_same hx (.refl _ _) hexact hfids henvs hprunedCache hspEnvs hspKeys
  levelEqs := hleq
  substIds := hc.substIds.mono hx (fun _ _ hk => hsids ▸ hk)
  lists0 := hx.lists _ _ hc.lists0
  spines0 := hx.spines _ _ hc.spines0

/-- Inserting a proven instantiation into `s.insts`. -/
theorem CacheOK.setInsts {W G} {s : nbe.Store} {env : env.Environment}
    {l' : table.Lossy 16#u32} {k : U64} {p a v : nbe.V} {vp va vr : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' v', LossyHas l' k' v' → LossyHas s.insts k' v' ∨ (k' = k ∧ v' = v))
    (hkVal : k.val = p.val * 2 ^ 32 + a.val)
    (hp : ReadsVal ⟨s, env⟩ p vp) (ha : ReadsVal ⟨s, env⟩ a va) (hv : ReadsVal ⟨s, env⟩ v vr)
    (hsc : ScopedBy (fun lvl => vp.Below lvl ∧ va.Below lvl) vr)
    (hu : UsableBy ((G.handles.val p).join (G.handles.val a)) (G.handles.val v))
    (hev : Evidence W G.locals ((G.handles.val p).join (G.handles.val a)) (.inst vp va vr)) :
    CacheOK W G ⟨{ s with insts := l' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with insts := l' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_batchB hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun v' t' hlk => let ⟨a0, τ0, ha0, hτ0, h1, h2, h3⟩ := hc.types v' t' hlk
      ⟨a0, τ0, ha0.mono hx, hτ0.mono hx, h1, h2, h3⟩)
    (fun n' ls' t' hlk => let ⟨us0, τ0, hl0, hτ0, h1, h2, h3⟩ := hc.constTypes n' ls' t' hlk
      ⟨us0, τ0, hx.lvls hl0, hτ0.mono hx, h1, h2, h3⟩)
    (fun k' v' hk' => by
      rcases hins k' v' hk' with hold | ⟨rfl, rfl⟩
      · obtain ⟨p0, a0, vp0, va0, vr0, h0, hp0, ha0, hv0, h1, h2, h3⟩ := hc.insts k' v' hold
        exact ⟨p0, a0, vp0, va0, vr0, h0, hp0.mono hx, ha0.mono hx, hv0.mono hx, h1, h2, h3⟩
      · exact ⟨p, a, vp, va, vr, hkVal, hp.mono hx, ha.mono hx, hv.mono hx, hsc, hu, hev⟩)
    (hc.levelEqs.mono hx (fun _ _ _ h => h))

/-- Inserting a proven constant type into `s.const_types`. -/
theorem CacheOK.setConstTypes {W G} {s : nbe.Store} {env : env.Environment}
    {m' : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {l : nbe.List} {t : nbe.V} {us : List Lvl} {τ : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' t', (k', t') ∈ m'.contents.entries →
      (k' = (n, l) ∧ t' = t) ∨ (k', t') ∈ s.const_types.contents.entries)
    (hl : (⟨s, env⟩ : Rd).LvlsReads l us)
    (hτ : ReadsVal ⟨s, env⟩ t τ) (hcl : Closed τ)
    (ho : G.handles.val t = .independent)
    (hev : Evidence W G.locals .independent (.constType n us τ)) :
    CacheOK W G ⟨{ s with const_types := m' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with const_types := m' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_batchB hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun v' t' hlk => let ⟨a0, τ0, ha0, hτ0, h1, h2, h3⟩ := hc.types v' t' hlk
      ⟨a0, τ0, ha0.mono hx, hτ0.mono hx, h1, h2, h3⟩)
    (fun n' ls' t' hlk => by
      rcases hins (n', ls') t' hlk with ⟨heq, rfl⟩ | hold
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨us, τ, hx.lvls hl, hτ.mono hx, hcl, ho, hev⟩
      · obtain ⟨us0, τ0, hl0, hτ0, h1, h2, h3⟩ := hc.constTypes n' ls' t' hold
        exact ⟨us0, τ0, hx.lvls hl0, hτ0.mono hx, h1, h2, h3⟩)
    (fun k' v' hk' => let ⟨p0, a0, vp0, va0, vr0, h0, hp0, ha0, hv0, h1, h2, h3⟩ := hc.insts k' v' hk'
      ⟨p0, a0, vp0, va0, vr0, h0, hp0.mono hx, ha0.mono hx, hv0.mono hx, h1, h2, h3⟩)
    (hc.levelEqs.mono hx (fun _ _ _ h => h))

/-- Inserting a proven IO value type into `s.types`. -/
theorem CacheOK.setTypes {W G} {s : nbe.Store} {env : env.Environment}
    {m' : std.collections.hash.map.HashMap nbe.V nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {v t : nbe.V} {a τ : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ v' t', (v', t') ∈ m'.contents.entries →
      (v' = v ∧ t' = t) ∨ (v', t') ∈ s.types.contents.entries)
    (ha : ReadsVal ⟨s, env⟩ v a) (hτ : ReadsVal ⟨s, env⟩ t τ)
    (hsc : ScopedBy a.Below τ)
    (hu : UsableBy (G.handles.val v) (G.handles.val t))
    (hev : Evidence W G.locals (G.handles.val v) (.vtype .io a τ)) :
    CacheOK W G ⟨{ s with types := m' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with types := m' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_batchB hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun v' t' hlk => by
      rcases hins v' t' hlk with ⟨rfl, rfl⟩ | hold
      · exact ⟨a, τ, ha.mono hx, hτ.mono hx, hsc, hu, hev⟩
      · obtain ⟨a0, τ0, ha0, hτ0, h1, h2, h3⟩ := hc.types v' t' hold
        exact ⟨a0, τ0, ha0.mono hx, hτ0.mono hx, h1, h2, h3⟩)
    (fun n' ls' t' hlk => let ⟨us0, τ0, hl0, hτ0, h1, h2, h3⟩ := hc.constTypes n' ls' t' hlk
      ⟨us0, τ0, hx.lvls hl0, hτ0.mono hx, h1, h2, h3⟩)
    (fun k' v' hk' => let ⟨p0, a0, vp0, va0, vr0, h0, hp0, ha0, hv0, h1, h2, h3⟩ := hc.insts k' v' hk'
      ⟨p0, a0, vp0, va0, vr0, h0, hp0.mono hx, ha0.mono hx, hv0.mono hx, h1, h2, h3⟩)
    (hc.levelEqs.mono hx (fun _ _ _ h => h))

/-- Inserting a proven level equality verdict into `s.level_eqs`. -/
theorem CacheOK.setLevelEqs {W G} {s : nbe.Store} {env : env.Environment}
    {m' : std.collections.hash.map.HashMap (U32 × U32) Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {a b : U32} {r : Bool} {u v : Lvl}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' r', (k', r') ∈ m'.contents.entries →
      (k' = (a, b) ∧ r' = r) ∨ (k', r') ∈ s.level_eqs.contents.entries)
    (hu : (⟨s, env⟩ : Rd).LvlReads a u) (hv : (⟨s, env⟩ : Rd).LvlReads b v)
    (ht : r = true → u = v)
    (hf : r = false → (a = 0#u32 ∨ b = 0#u32) → u ≠ v) :
    CacheOK W G ⟨{ s with level_eqs := m' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with level_eqs := m' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hc.of_cache_batchB hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun v' t' hlk => let ⟨a0, τ0, ha0, hτ0, h1, h2, h3⟩ := hc.types v' t' hlk
      ⟨a0, τ0, ha0.mono hx, hτ0.mono hx, h1, h2, h3⟩)
    (fun n' ls' t' hlk => let ⟨us0, τ0, hl0, hτ0, h1, h2, h3⟩ := hc.constTypes n' ls' t' hlk
      ⟨us0, τ0, hx.lvls hl0, hτ0.mono hx, h1, h2, h3⟩)
    (fun k' v' hk' => let ⟨p0, a0, vp0, va0, vr0, h0, hp0, ha0, hv0, h1, h2, h3⟩ := hc.insts k' v' hk'
      ⟨p0, a0, vp0, va0, vr0, h0, hp0.mono hx, ha0.mono hx, hv0.mono hx, h1, h2, h3⟩)
    (fun a' b' r' hlk => by
      rcases hins (a', b') r' hlk with ⟨heq, rfl⟩ | hold
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨u, v, hx.lvl hu, hx.lvl hv, ht, hf⟩
      · obtain ⟨u0, v0, hu0, hv0, ht0, hf0⟩ := hc.levelEqs a' b' r' hold
        exact ⟨u0, v0, hx.lvl hu0, hx.lvl hv0, ht0, hf0⟩)

/-- Inserting a proven unfolded definition body into `s.unfolded`. -/
theorem CacheOK.setUnfolded {W G} {s : nbe.Store} {env : env.Environment}
    {m' : std.collections.hash.map.HashMap (U32 × nbe.List) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {l : nbe.List} {v : nbe.V} {us : List Lvl} {d : DeclInfo} {val : U32}
    {hints : Kernel.env.Hints} {a : CVal} {σ₀ : CEnv}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' v', (k', v') ∈ m'.contents.entries →
      (k' = (n, l) ∧ v' = v) ∨ (k', v') ∈ s.unfolded.contents.entries)
    (hl : (⟨s, env⟩ : Rd).LvlsReads l us) (hd : W.decl n = some d)
    (hkind : d.kind = .Definition val hints) (hsafe : d.Safe) (hlen : d.params.length = us.length)
    (ha : ReadsVal ⟨s, env⟩ v a) (hcl : Closed a) (ho : G.handles.val v = .independent)
    (hroot : σ₀.IsRoot d.params us)
    (hev : Evidence W G.locals .independent (.eval σ₀ val a)) :
    CacheOK W G ⟨{ s with unfolded := m' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with unfolded := m' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine
    { propVal := fun hne => let ⟨h1, h2⟩ := hc.propVal hne; ⟨h1.mono hx, h2⟩
      whnf := fun v0 sl hget hne => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.whnf v0 sl hget hne
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      domain := fun v0 sl hget hne => let ⟨a0, D0, h1, h2, h3, h4, h5⟩ := hc.domain v0 sl hget hne
        ⟨a0, D0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      red := fun v0 sl hget h1 h2 => let ⟨a0, b0, h3, h4, h5, h6, h7⟩ := hc.red v0 sl hget h1 h2
        ⟨a0, b0, h3.mono hx, h4.mono hx, h5, h6, h7⟩
      props := fun v0 b hlk => let ⟨a0, h1, h2⟩ := hc.props v0 b hlk; ⟨a0, h1.mono hx, h2⟩
      eval := fun k v0 hk => let ⟨e0, ex0, σ0, a0, h1, h2, h3, h4, h5, h6⟩ := hc.eval k v0 hk
        ⟨e0, ex0, σ0, a0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      consts := fun k v0 hk => let ⟨sub, ex0, f, a0, h1, h2, h3, h4, h5, h6⟩ := hc.consts k v0 hk
        ⟨sub, ex0, f, a0, h1, hx.subst h2, h3.mono hx, h4, h5, h6⟩
      types := fun v0 t0 hlk => let ⟨a0, τ0, h1, h2, h3, h4, h5⟩ := hc.types v0 t0 hlk
        ⟨a0, τ0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      checked := fun k t0 hk => let ⟨sc, v0, a0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.checked k t0 hk
        ⟨sc, v0, a0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      infer := fun k ent hk => let ⟨e0, ex0, σ0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.infer k ent hk
        ⟨e0, ex0, σ0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      constTypes := fun n0 l0 t0 hlk => let ⟨us0, τ0, h1, h2, h3, h4, h5⟩ := hc.constTypes n0 l0 t0 hlk
        ⟨us0, τ0, hx.lvls h1, h2.mono hx, h3, h4, h5⟩
      unfolded := fun n0 l0 v0 hlk => by
        rcases hins (n0, l0) v0 hlk with ⟨heq, rfl⟩ | hold
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨us, d, val, hints, a, σ₀, hx.lvls hl, hd, hkind, hsafe, hlen, ha.mono hx, hcl, ho, hroot, hev⟩
        · obtain ⟨us0, d0, val0, hi0, a0, σ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc.unfolded n0 l0 v0 hold
          exact ⟨us0, d0, val0, hi0, a0, σ0, hx.lvls h1, h2, h3, h4, h5, h6.mono hx, h7, h8, h9, h10⟩
      equal := fun idx tbl htbl k u hk => let ⟨x, y, a0, b0, h1, h2, h3, h4⟩ := hc.equal idx tbl htbl k u hk
        ⟨x, y, a0, b0, h1, h2.mono hx, h3.mono hx, h4⟩
      insts := fun k v0 hk => let ⟨p, a0, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := hc.insts k v0 hk
        ⟨p, a0, vp, va, vr, h1, h2.mono hx, h3.mono hx, h4.mono hx, h5, h6, h7⟩
      sorts := hc.sorts.mono hx (fun _ _ hk => hk)
      sortsOrigin := hc.sortsOrigin
      vars := hc.vars.mono hx (fun _ _ hk => hk)
      varsOrigin := fun k v0 hk => let ⟨l0, ty0, h1, h2, h3, h4⟩ := hc.varsOrigin k v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp h3
        ⟨l0, ty0, h1, by simp [hx.vals v0 xv hxv], by simp [hx.vals ty0 xt hxt], h4⟩
      heads := hc.heads.mono hx rfl (fun _ _ hk => hk)
      headsOrigin := fun k v0 hk => let ⟨h1, h2⟩ := hc.headsOrigin k v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h1
        ⟨by simp [hx.vals v0 xv hxv], h2⟩
      literals := hc.literals.mono hx (fun _ _ hk => hk)
      literalsOrigin := hc.literalsOrigin
      natIds := hc.natIds.mono hx (fun _ _ hk => hk)
      natIdsOrigin := hc.natIdsOrigin
      listTables := hc.listTables.mono hx (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk)
      imported := hc.imported.mono hx rfl
      constLists := hc.constLists.mono hx rfl
      constSubstLists := hc.constSubstLists.mono hx (fun _ _ hk => hk)
      substLevels := hc.substLevels.mono hx rfl
      substLists := hc.substLists.mono hx rfl
      extended := hc.extended.mono hx (fun _ hk => hk)
      extendedOrigin := fun e0 hk => let ⟨nd, h1, h2, h3, h4⟩ := hc.extendedOrigin e0 hk
        let ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h3
        ⟨nd, hx.envs e0 nd h1, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv], h4⟩
      envChain := hc.envChain.mono_same_envs rfl
      substRoots := by
        obtain ⟨⟨rn, hrn, h1, h2, h3⟩, hsr⟩ := hc.substRoots
        exact ⟨⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩, fun idx sb hsb =>
          let ⟨rn0, hrn0, a1, a2, a3⟩ := hsr idx sb hsb; ⟨rn0, hx.envs _ _ hrn0, a1, a2, a3⟩⟩
      substRootsOrigin := hc.substRootsOrigin
      scopes := hc.scopes
      keyEnv := hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl
      levelEqs := hc.levelEqs.mono hx (fun _ _ _ h => h)
      substIds := hc.substIds.mono hx (fun _ _ hk => hk)
      lists0 := hx.lists _ _ hc.lists0
      spines0 := hx.spines _ _ hc.spines0 }

/-- Inserting a proven full value-typing entry into `s.checked`. -/
theorem CacheOK.setChecked {W G} {s : nbe.Store} {env : env.Environment}
    {t' : table.Table nbe.V} {k : U64} {v tv : nbe.V} {sc : U32} {a τ : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' v', TableHas t' k' v' → (k' = k ∧ v' = tv) ∨ TableHas s.checked k' v')
    (hkVal : k.val = v.val * 2 ^ 32 + sc.val)
    (ha : ReadsVal ⟨s, env⟩ v a)
    (hτ : ReadsVal ⟨s, env⟩ tv τ)
    (hsc : ScopedBy a.Below τ)
    (hu : UsableBy (G.handles.val v) (G.handles.val tv))
    (hev : ScopedEvidence W G (G.handles.val v) sc.val (.vtype .full a τ)) :
    CacheOK W G ⟨{ s with checked := t' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with checked := t' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { propVal := fun hne => let ⟨hr, ho⟩ := hc.propVal hne; ⟨hr.mono hx, ho⟩
      whnf := fun v0 slot hs0 hm => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.whnf v0 slot hs0 hm
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      domain := fun v0 slot hs0 hm => let ⟨a0, d0, h1, h2, h3, h4, h5⟩ := hc.domain v0 slot hs0 hm
        ⟨a0, d0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      red := fun v0 slot hs0 hm hs1 => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.red v0 slot hs0 hm hs1
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      props := fun v0 b hlk => let ⟨a0, h1, h2⟩ := hc.props v0 b hlk; ⟨a0, h1.mono hx, h2⟩
      eval := fun k0 v0 hk => let ⟨e0, ex0, σ0, a0, h1, h2, h3, h4, h5, h6⟩ := hc.eval k0 v0 hk
        ⟨e0, ex0, σ0, a0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      consts := fun k0 v0 hk => let ⟨sb, ex0, f, a0, h1, h2, h3, h4, h5, h6⟩ := hc.consts k0 v0 hk
        ⟨sb, ex0, f, a0, h1, hx.subst h2, h3.mono hx, h4, h5, h6⟩
      types := fun v0 t0 hlk => let ⟨a0, τ0, h1, h2, h3, h4, h5⟩ := hc.types v0 t0 hlk
        ⟨a0, τ0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      checked := fun k0 t0 hk => by
        rcases hins k0 t0 hk with ⟨rfl, rfl⟩ | hold
        · exact ⟨sc, v, a, τ, hkVal, ha.mono hx, hτ.mono hx, hsc, hu, hev⟩
        · obtain ⟨sc0, v0, a0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.checked k0 t0 hold
          exact ⟨sc0, v0, a0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      infer := fun k0 ent hk => let ⟨e0, ex0, σ0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.infer k0 ent hk
        ⟨e0, ex0, σ0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      constTypes := fun n0 l0 t0 hlk => let ⟨us0, τ0, h1, h2, h3, h4, h5⟩ := hc.constTypes n0 l0 t0 hlk
        ⟨us0, τ0, hx.lvls h1, h2.mono hx, h3, h4, h5⟩
      unfolded := fun n0 l0 v0 hlk =>
        let ⟨us0, d0, val0, hi0, a0, σ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc.unfolded n0 l0 v0 hlk
        ⟨us0, d0, val0, hi0, a0, σ0, hx.lvls h1, h2, h3, h4, h5, h6.mono hx, h7, h8, h9, h10⟩
      equal := fun idx tbl htbl k0 u hk => let ⟨x, y, a0, b0, h1, h2, h3, h4⟩ := hc.equal idx tbl htbl k0 u hk
        ⟨x, y, a0, b0, h1, h2.mono hx, h3.mono hx, h4⟩
      insts := fun k0 v0 hk => let ⟨p, a0, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := hc.insts k0 v0 hk
        ⟨p, a0, vp, va, vr, h1, h2.mono hx, h3.mono hx, h4.mono hx, h5, h6, h7⟩
      sorts := hc.sorts.mono hx (fun _ _ hk => hk)
      sortsOrigin := hc.sortsOrigin
      vars := hc.vars.mono hx (fun _ _ hk => hk)
      varsOrigin := fun k0 v0 hk => let ⟨l0, ty0, h1, h2, h3, h4⟩ := hc.varsOrigin k0 v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp h3
        ⟨l0, ty0, h1, by simp [hx.vals v0 xv hxv], by simp [hx.vals ty0 xt hxt], h4⟩
      heads := hc.heads.mono hx rfl (fun _ _ hk => hk)
      headsOrigin := fun k0 v0 hk => let ⟨h1, h2⟩ := hc.headsOrigin k0 v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h1
        ⟨by simp [hx.vals v0 xv hxv], h2⟩
      literals := hc.literals.mono hx (fun _ _ hk => hk)
      literalsOrigin := hc.literalsOrigin
      natIds := hc.natIds.mono hx (fun _ _ hk => hk)
      natIdsOrigin := hc.natIdsOrigin
      listTables := hc.listTables.mono hx (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk)
      imported := hc.imported.mono hx rfl
      constLists := hc.constLists.mono hx rfl
      constSubstLists := hc.constSubstLists.mono hx (fun _ _ hk => hk)
      substLevels := hc.substLevels.mono hx rfl
      substLists := hc.substLists.mono hx rfl
      extended := hc.extended.mono hx (fun _ hk => hk)
      extendedOrigin := fun e0 hk => let ⟨nd, h1, h2, h3, h4⟩ := hc.extendedOrigin e0 hk
        let ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h3
        ⟨nd, hx.envs e0 nd h1, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv], h4⟩
      envChain := hc.envChain.mono_same_envs rfl
      substRoots := by
        obtain ⟨⟨rn, hrn, h1, h2, h3⟩, hsr⟩ := hc.substRoots
        exact ⟨⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩, fun idx sb hsb =>
          let ⟨rn0, hrn0, a1, a2, a3⟩ := hsr idx sb hsb; ⟨rn0, hx.envs _ _ hrn0, a1, a2, a3⟩⟩
      substRootsOrigin := hc.substRootsOrigin
      scopes := hc.scopes
      keyEnv := hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl
      levelEqs := hc.levelEqs.mono hx (fun _ _ _ h => h)
      substIds := hc.substIds.mono hx (fun _ _ hk => hk)
      lists0 := hx.lists _ _ hc.lists0
      spines0 := hx.spines _ _ hc.spines0 }

/-- Inserting a proven source-inference entry into `s.infer`. -/
theorem CacheOK.setInfer {W G} {s : nbe.Store} {env : env.Environment}
    {t' : table.Table (nbe.V × U32)} {k : U64} {envId : nbe.EnvId} {e : U32}
    {tv : nbe.V} {stamp : U32} {σ : CEnv} {τ : CVal}
    (hc : CacheOK W G ⟨s, env⟩)
    (hins : ∀ k' ent', TableHas t' k' ent' → (k' = k ∧ ent' = (tv, stamp)) ∨ TableHas s.infer k' ent')
    (hkVal : k.val = envId.val * 2 ^ 32 + e.val)
    (henv : EnvRep ⟨s, env⟩ envId σ)
    (hτ : ReadsVal ⟨s, env⟩ tv τ)
    (hsc : ScopedBy σ.Below τ)
    (hu : UsableBy (G.handles.env envId) (G.handles.val tv))
    (hev : InferEvidence W G (G.handles.env envId) stamp.val σ e τ) :
    CacheOK W G ⟨{ s with infer := t' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with infer := t' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { propVal := fun hne => let ⟨hr, ho⟩ := hc.propVal hne; ⟨hr.mono hx, ho⟩
      whnf := fun v0 slot hs0 hm => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.whnf v0 slot hs0 hm
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      domain := fun v0 slot hs0 hm => let ⟨a0, d0, h1, h2, h3, h4, h5⟩ := hc.domain v0 slot hs0 hm
        ⟨a0, d0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      red := fun v0 slot hs0 hm hs1 => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.red v0 slot hs0 hm hs1
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      props := fun v0 b hlk => let ⟨a0, h1, h2⟩ := hc.props v0 b hlk; ⟨a0, h1.mono hx, h2⟩
      eval := fun k0 v0 hk => let ⟨e0, ex0, σ0, a0, h1, h2, h3, h4, h5, h6⟩ := hc.eval k0 v0 hk
        ⟨e0, ex0, σ0, a0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      consts := fun k0 v0 hk => let ⟨sb, ex0, f, a0, h1, h2, h3, h4, h5, h6⟩ := hc.consts k0 v0 hk
        ⟨sb, ex0, f, a0, h1, hx.subst h2, h3.mono hx, h4, h5, h6⟩
      types := fun v0 t0 hlk => let ⟨a0, τ0, h1, h2, h3, h4, h5⟩ := hc.types v0 t0 hlk
        ⟨a0, τ0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      checked := fun k0 t0 hk => let ⟨sc0, v0, a0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.checked k0 t0 hk
        ⟨sc0, v0, a0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      infer := fun k0 ent hk => by
        rcases hins k0 ent hk with ⟨rfl, rfl⟩ | hold
        · exact ⟨envId, e, σ, τ, hkVal, henv.mono hx, hτ.mono hx, hsc, hu, hev⟩
        · obtain ⟨e0, ex0, σ0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.infer k0 ent hold
          exact ⟨e0, ex0, σ0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      constTypes := fun n0 l0 t0 hlk => let ⟨us0, τ0, h1, h2, h3, h4, h5⟩ := hc.constTypes n0 l0 t0 hlk
        ⟨us0, τ0, hx.lvls h1, h2.mono hx, h3, h4, h5⟩
      unfolded := fun n0 l0 v0 hlk =>
        let ⟨us0, d0, val0, hi0, a0, σ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc.unfolded n0 l0 v0 hlk
        ⟨us0, d0, val0, hi0, a0, σ0, hx.lvls h1, h2, h3, h4, h5, h6.mono hx, h7, h8, h9, h10⟩
      equal := fun idx tbl htbl k0 u hk => let ⟨x, y, a0, b0, h1, h2, h3, h4⟩ := hc.equal idx tbl htbl k0 u hk
        ⟨x, y, a0, b0, h1, h2.mono hx, h3.mono hx, h4⟩
      insts := fun k0 v0 hk => let ⟨p, a0, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := hc.insts k0 v0 hk
        ⟨p, a0, vp, va, vr, h1, h2.mono hx, h3.mono hx, h4.mono hx, h5, h6, h7⟩
      sorts := hc.sorts.mono hx (fun _ _ hk => hk)
      sortsOrigin := hc.sortsOrigin
      vars := hc.vars.mono hx (fun _ _ hk => hk)
      varsOrigin := fun k0 v0 hk => let ⟨l0, ty0, h1, h2, h3, h4⟩ := hc.varsOrigin k0 v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp h3
        ⟨l0, ty0, h1, by simp [hx.vals v0 xv hxv], by simp [hx.vals ty0 xt hxt], h4⟩
      heads := hc.heads.mono hx rfl (fun _ _ hk => hk)
      headsOrigin := fun k0 v0 hk => let ⟨h1, h2⟩ := hc.headsOrigin k0 v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h1
        ⟨by simp [hx.vals v0 xv hxv], h2⟩
      literals := hc.literals.mono hx (fun _ _ hk => hk)
      literalsOrigin := hc.literalsOrigin
      natIds := hc.natIds.mono hx (fun _ _ hk => hk)
      natIdsOrigin := hc.natIdsOrigin
      listTables := hc.listTables.mono hx (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk)
      imported := hc.imported.mono hx rfl
      constLists := hc.constLists.mono hx rfl
      constSubstLists := hc.constSubstLists.mono hx (fun _ _ hk => hk)
      substLevels := hc.substLevels.mono hx rfl
      substLists := hc.substLists.mono hx rfl
      extended := hc.extended.mono hx (fun _ hk => hk)
      extendedOrigin := fun e0 hk => let ⟨nd, h1, h2, h3, h4⟩ := hc.extendedOrigin e0 hk
        let ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h3
        ⟨nd, hx.envs e0 nd h1, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv], h4⟩
      envChain := hc.envChain.mono_same_envs rfl
      substRoots := by
        obtain ⟨⟨rn, hrn, h1, h2, h3⟩, hsr⟩ := hc.substRoots
        exact ⟨⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩, fun idx sb hsb =>
          let ⟨rn0, hrn0, a1, a2, a3⟩ := hsr idx sb hsb; ⟨rn0, hx.envs _ _ hrn0, a1, a2, a3⟩⟩
      substRootsOrigin := hc.substRootsOrigin
      scopes := hc.scopes
      keyEnv := hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl
      levelEqs := hc.levelEqs.mono hx (fun _ _ _ h => h)
      substIds := hc.substIds.mono hx (fun _ _ hk => hk)
      lists0 := hx.lists _ _ hc.lists0
      spines0 := hx.spines _ _ hc.spines0 }

/-- Updating `s.equal` with a new array whose tables preserve the `ConversionEvidence` invariant. -/
theorem CacheOK.setEqual {W G} {s : nbe.Store} {env : env.Environment}
    {eq' : Array (table.Table Unit) 2#usize}
    (hc : CacheOK W G ⟨s, env⟩)
    (heq : ∀ (idx : Nat) (tbl : table.Table Unit), eq'.val[idx]? = some tbl →
      ∀ (k : U64) (u : Unit), TableHas tbl k u →
        ∃ (x y : nbe.V) (a b : CVal), k.val = x.val * 2 ^ 32 + y.val ∧
          ReadsVal ⟨s, env⟩ x a ∧ ReadsVal ⟨s, env⟩ y b ∧
          ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b) :
    CacheOK W G ⟨{ s with equal := eq' }, env⟩ := by
  have hx : StoreExtends ⟨s, env⟩ ⟨{ s with equal := eq' }, env⟩ :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { propVal := fun hne => let ⟨hr, ho⟩ := hc.propVal hne; ⟨hr.mono hx, ho⟩
      whnf := fun v0 slot hs0 hm => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.whnf v0 slot hs0 hm
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      domain := fun v0 slot hs0 hm => let ⟨a0, d0, h1, h2, h3, h4, h5⟩ := hc.domain v0 slot hs0 hm
        ⟨a0, d0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      red := fun v0 slot hs0 hm hs1 => let ⟨a0, b0, h1, h2, h3, h4, h5⟩ := hc.red v0 slot hs0 hm hs1
        ⟨a0, b0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      props := fun v0 b hlk => let ⟨a0, h1, h2⟩ := hc.props v0 b hlk; ⟨a0, h1.mono hx, h2⟩
      eval := fun k0 v0 hk => let ⟨e0, ex0, σ0, a0, h1, h2, h3, h4, h5, h6⟩ := hc.eval k0 v0 hk
        ⟨e0, ex0, σ0, a0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      consts := fun k0 v0 hk => let ⟨sb, ex0, f, a0, h1, h2, h3, h4, h5, h6⟩ := hc.consts k0 v0 hk
        ⟨sb, ex0, f, a0, h1, hx.subst h2, h3.mono hx, h4, h5, h6⟩
      types := fun v0 t0 hlk => let ⟨a0, τ0, h1, h2, h3, h4, h5⟩ := hc.types v0 t0 hlk
        ⟨a0, τ0, h1.mono hx, h2.mono hx, h3, h4, h5⟩
      checked := fun k0 t0 hk => let ⟨sc0, v0, a0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.checked k0 t0 hk
        ⟨sc0, v0, a0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      infer := fun k0 ent hk => let ⟨e0, ex0, σ0, τ0, h1, h2, h3, h4, h5, h6⟩ := hc.infer k0 ent hk
        ⟨e0, ex0, σ0, τ0, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      constTypes := fun n0 l0 t0 hlk => let ⟨us0, τ0, h1, h2, h3, h4, h5⟩ := hc.constTypes n0 l0 t0 hlk
        ⟨us0, τ0, hx.lvls h1, h2.mono hx, h3, h4, h5⟩
      unfolded := fun n0 l0 v0 hlk =>
        let ⟨us0, d0, val0, hi0, a0, σ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc.unfolded n0 l0 v0 hlk
        ⟨us0, d0, val0, hi0, a0, σ0, hx.lvls h1, h2, h3, h4, h5, h6.mono hx, h7, h8, h9, h10⟩
      equal := fun idx tbl htbl k0 u hk => by
        obtain ⟨x, y, a0, b0, h1, h2, h3, h4⟩ := heq idx tbl htbl k0 u hk
        exact ⟨x, y, a0, b0, h1, h2.mono hx, h3.mono hx, h4⟩
      insts := fun k0 v0 hk => let ⟨p, a0, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := hc.insts k0 v0 hk
        ⟨p, a0, vp, va, vr, h1, h2.mono hx, h3.mono hx, h4.mono hx, h5, h6, h7⟩
      sorts := hc.sorts.mono hx (fun _ _ hk => hk)
      sortsOrigin := hc.sortsOrigin
      vars := hc.vars.mono hx (fun _ _ hk => hk)
      varsOrigin := fun k0 v0 hk => let ⟨l0, ty0, h1, h2, h3, h4⟩ := hc.varsOrigin k0 v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xt, hxt⟩ := Option.isSome_iff_exists.mp h3
        ⟨l0, ty0, h1, by simp [hx.vals v0 xv hxv], by simp [hx.vals ty0 xt hxt], h4⟩
      heads := hc.heads.mono hx rfl (fun _ _ hk => hk)
      headsOrigin := fun k0 v0 hk => let ⟨h1, h2⟩ := hc.headsOrigin k0 v0 hk
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h1
        ⟨by simp [hx.vals v0 xv hxv], h2⟩
      literals := hc.literals.mono hx (fun _ _ hk => hk)
      literalsOrigin := hc.literalsOrigin
      natIds := hc.natIds.mono hx (fun _ _ hk => hk)
      natIdsOrigin := hc.natIdsOrigin
      listTables := hc.listTables.mono hx (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk)
      imported := hc.imported.mono hx rfl
      constLists := hc.constLists.mono hx rfl
      constSubstLists := hc.constSubstLists.mono hx (fun _ _ hk => hk)
      substLevels := hc.substLevels.mono hx rfl
      substLists := hc.substLists.mono hx rfl
      extended := hc.extended.mono hx (fun _ hk => hk)
      extendedOrigin := fun e0 hk => let ⟨nd, h1, h2, h3, h4⟩ := hc.extendedOrigin e0 hk
        let ⟨xp, hxp⟩ := Option.isSome_iff_exists.mp h2
        let ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h3
        ⟨nd, hx.envs e0 nd h1, by simp [hx.envs _ xp hxp], by simp [hx.vals _ xv hxv], h4⟩
      envChain := hc.envChain.mono_same_envs rfl
      substRoots := by
        obtain ⟨⟨rn, hrn, h1, h2, h3⟩, hsr⟩ := hc.substRoots
        exact ⟨⟨rn, hx.envs _ _ hrn, h1, h2, h3⟩, fun idx sb hsb =>
          let ⟨rn0, hrn0, a1, a2, a3⟩ := hsr idx sb hsb; ⟨rn0, hx.envs _ _ hrn0, a1, a2, a3⟩⟩
      substRootsOrigin := hc.substRootsOrigin
      scopes := hc.scopes
      keyEnv := hc.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl
      levelEqs := hc.levelEqs.mono hx (fun _ _ _ h => h)
      substIds := hc.substIds.mono hx (fun _ _ hk => hk)
      lists0 := hx.lists _ _ hc.lists0
      spines0 := hx.spines _ _ hc.spines0 }

end Layered.Nbe.Physical

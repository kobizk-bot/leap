import Layered.Check.Independent
import Layered.Check.Strengthen
import Layered.Check.Unannotate

/-!
# Scoping of Raw Terms

A raw term is closed when it mentions no free local. Closing a local removes it; binding a list of
locals leaves the locals of a binder's domain outside the binders before it, and the locals of the body
outside all binders.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem freeBound_eq_zero_iff {t : RawTerm} : t.freeBound = 0 ↔ ∀ i, ¬ FreeIn i t := by
  constructor
  · intro h i hi
    have := freeIn_lt hi
    omega
  · intro h
    induction t with
    | free v => exact absurd rfl (h v)
    | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      simp only [RawTerm.freeBound]
      rw [ihf (fun i hi => h i (.inl hi)), iha (fun i hi => h i (.inr hi))]
      rfl
    | letE t v b iht ihv ihb =>
      simp only [RawTerm.freeBound]
      rw [iht (fun i hi => h i (.inl hi)), ihv (fun i hi => h i (.inr (.inl hi))),
        ihb (fun i hi => h i (.inr (.inr hi)))]
      rfl
    | proj n k s ihs =>
      simp only [RawTerm.freeBound]
      exact ihs (fun i hi => h i hi)
    | _ => rfl

theorem freeIn_close {i v : U32} : ∀ {t : RawTerm} {d : Nat}, FreeIn i (t.close v d) → FreeIn i t ∧ i ≠ v
  | .free w, d, h => by
    simp only [RawTerm.close] at h
    split at h
    · exact absurd h (by simp [FreeIn])
    · rename_i hw
      simp only [FreeIn] at h
      subst h
      exact ⟨rfl, hw⟩
  | .app f a, d, h | .lam f a, d, h | .pi f a, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr h1, h2⟩
  | .letE t x b, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    rcases h with h | h | h
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr (.inl h1), h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr (.inr h1), h2⟩
  | .proj n k s, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    obtain ⟨h1, h2⟩ := freeIn_close h
    exact ⟨h1, h2⟩
  | .bound _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => by
    simp [RawTerm.close, FreeIn] at h

theorem freeIn_binderRaw {i : U32} {lam : Bool} {T b : RawTerm} (h : FreeIn i (binderRaw lam T b)) :
    FreeIn i T ∨ FreeIn i b := by
  cases lam <;> simpa [binderRaw, FreeIn] using h

/-- A free local of a bound term is in a binder's domain and none of the binders before it, or in the
body and none of the binders. -/
theorem freeIn_bindRaw {i : U32} {lam : Bool} :
    ∀ {xs : List (U32 × RawTerm)} {b : RawTerm}, FreeIn i (bindRaw lam xs b) →
      (∃ (k : Nat) (hk : k < xs.length), FreeIn i (xs[k]'hk).2 ∧ ∀ (j : Nat) (hj : j < k), (xs[j]'(by omega)).1 ≠ i) ∨
      (FreeIn i b ∧ ∀ p ∈ xs, p.1 ≠ i)
  | [], b, h => .inr ⟨h, by simp⟩
  | p :: ps, b, h => by
    simp only [bindRaw, List.foldr_cons] at h
    rcases freeIn_binderRaw h with h | h
    · exact .inl ⟨0, by simp, h, fun j hj => absurd hj (by omega)⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h
      rcases freeIn_bindRaw (xs := ps) h1 with ⟨k, hk, hf, hb⟩ | ⟨hf, hb⟩
      · refine .inl ⟨k + 1, by simp; omega, by simpa using hf, fun j hj => ?_⟩
        cases j with
        | zero => exact fun e => h2 e.symm
        | succ j => simpa using hb j (by omega)
      · refine .inr ⟨hf, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun e => h2 e.symm
        · exact hb q hq

theorem freeIn_shift {i : U32} : ∀ {t : RawTerm} {c a : Nat}, FreeIn i (t.shift c a) → FreeIn i t
  | .bound _, _, _, h => by simp [RawTerm.shift, FreeIn] at h
  | .free _, _, _, h => h
  | .app _ _, _, _, h | .lam _ _, _, _, h | .pi _ _, _, _, h => by
    simp only [RawTerm.shift, FreeIn] at h ⊢
    exact h.imp freeIn_shift freeIn_shift
  | .letE _ _ _, _, _, h => by
    simp only [RawTerm.shift, FreeIn] at h ⊢
    exact h.imp freeIn_shift (Or.imp freeIn_shift freeIn_shift)
  | .proj _ _ _, _, _, h => by simp only [RawTerm.shift, FreeIn] at h ⊢; exact freeIn_shift h
  | .sort _, _, _, h | .const _ _, _, _, h | .natLit _, _, _, h | .strLit _, _, _, h => by
    simp [RawTerm.shift, FreeIn] at h

/-- A free local of a substitution is a free local of the term or of a substituted argument. -/
theorem freeIn_substBlock {i : U32} {args : List RawTerm} :
    ∀ {t : RawTerm} {d : Nat}, FreeIn i (t.substBlock args d) → FreeIn i t ∨ ∃ a ∈ args, FreeIn i a
  | .bound k, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [FreeIn] at h
    · split at h
      · exact .inr ⟨_, List.getElem_mem _, freeIn_shift h⟩
      · simp [FreeIn] at h
  | .free _, _, h => .inl h
  | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => by
    simp only [RawTerm.substBlock, FreeIn] at h ⊢
    rcases h with h | h
    · exact (freeIn_substBlock h).imp .inl id
    · exact (freeIn_substBlock h).imp .inr id
  | .letE _ _ _, _, h => by
    simp only [RawTerm.substBlock, FreeIn] at h ⊢
    rcases h with h | h | h
    · exact (freeIn_substBlock h).imp .inl id
    · exact (freeIn_substBlock h).imp (fun h => .inr (.inl h)) id
    · exact (freeIn_substBlock h).imp (fun h => .inr (.inr h)) id
  | .proj _ _ _, _, h => by simp only [RawTerm.substBlock, FreeIn] at h ⊢; exact freeIn_substBlock h
  | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => by
    simp [RawTerm.substBlock, FreeIn] at h

/-- A free local of an annotation-stripped term is a free local of the term. -/
theorem freeIn_unannotates {un bin : List (Option U32)} {r r' : RawTerm} (h : Unannotates un bin r r') {i : U32}
    (hi : FreeIn i r') : FreeIn i r := by
  induction h with
  | done _ _ => exact hi
  | unary _ _ ih => exact .inr (ih hi)
  | binary _ _ ih => exact .inl (.inr (ih hi))


/-! ### Free locals of a term DAG and of its raw term -/

section
variable {node : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}

theorem cTermFrees_of_freeIn (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ {i : U32}, FreeIn i raw → CTermFrees node e i.val := by
  intro e raw hr
  induction hr with
  | free h => intro i hi; simp only [FreeIn] at hi; subst hi; exact .free (by rw [hn]; exact h)
  | app h _ _ ihf iha =>
    intro i hi
    rcases hi with hi | hi
    · exact .appL (by rw [hn]; exact h) (ihf hi)
    · exact .appR (by rw [hn]; exact h) (iha hi)
  | lam h _ _ iht ihb =>
    intro i hi
    rcases hi with hi | hi
    · exact .lamDom (by rw [hn]; exact h) (iht hi)
    · exact .lamBody (by rw [hn]; exact h) (ihb hi)
  | pi h _ _ iht ihb =>
    intro i hi
    rcases hi with hi | hi
    · exact .piDom (by rw [hn]; exact h) (iht hi)
    · exact .piBody (by rw [hn]; exact h) (ihb hi)
  | letE h _ _ _ iht ihv ihb =>
    intro i hi
    rcases hi with hi | hi | hi
    · exact .letTy (by rw [hn]; exact h) (iht hi)
    · exact .letVal (by rw [hn]; exact h) (ihv hi)
    · exact .letBody (by rw [hn]; exact h) (ihb hi)
  | proj h _ ihs => intro i hi; exact .projRecv (by rw [hn]; exact h) (ihs hi)
  | _ => intro i hi; simp [FreeIn] at hi

theorem freeIn_of_cTermFrees (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {i : Nat}, CTermFrees node e i → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      ∃ v : U32, v.val = i ∧ FreeIn v raw := by
  intro e i h
  induction h with
  | free h0 =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all
    exact ⟨_, rfl, rfl⟩
  | projRecv h0 _ ih =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all
    rename_i rs hs
    obtain ⟨v, hv, hf⟩ := ih (by assumption)
    exact ⟨v, hv, hf⟩
  | appL h0 _ ih | appR h0 _ ih | lamDom h0 _ ih | lamBody h0 _ ih | piDom h0 _ ih | piBody h0 _ ih
  | letTy h0 _ ih | letVal h0 _ ih | letBody h0 _ ih =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all
    obtain ⟨v, hv, hf⟩ := ih (by assumption)
    exact ⟨v, hv, by simp [FreeIn, hf]⟩

/-- A term is closed exactly when its DAG reaches no free variable. -/
theorem freeBound_zero_iff_noFrees (hn : ∀ e, node e = nodes e.val) {e : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes e raw) : raw.freeBound = 0 ↔ ∀ i, ¬ CTermFrees node e i := by
  rw [freeBound_eq_zero_iff]
  constructor
  · intro h i hi
    obtain ⟨v, -, hv⟩ := freeIn_of_cTermFrees hn hi hr
    exact h v hv
  · intro h i hi
    exact h _ (cTermFrees_of_freeIn hn hr hi)

end


/-! ### Term DAG facts over a larger node arena -/

section
variable {node node' : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}

theorem node_old (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val)
    {e : U32} {raw : RawTerm} {X : expr_ast.Node} (hr : RawTermDenotes nodes e raw) (h0 : node' e = some X) :
    nodes e.val = some X := by
  obtain ⟨n, hc⟩ : ∃ n, nodes e.val = some n := by cases hr <;> exact ⟨_, ‹_›⟩
  have := hx e n (by rw [hn]; exact hc)
  rw [h0] at this
  cases this
  exact hc

theorem cTermFrees_back (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {i : Nat}, CTermFrees node' e i → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      CTermFrees node e i := by
  intro e i h
  induction h with
  | free h0 => intro raw hr; exact .free (by rw [hn]; exact node_old hx hn hr h0)
  | projRecv h0 _ ih =>
    intro raw hr
    have hc := node_old hx hn hr h0
    obtain ⟨rx, -, hrx⟩ := raw_inv hc hr
    exact .projRecv (by rw [hn]; exact hc) (ih hrx)
  | appL h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appL (by rw [hn]; exact hc) (ih hrx)
  | appR h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appR (by rw [hn]; exact hc) (ih hry)
  | lamDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamDom (by rw [hn]; exact hc) (ih hrx)
  | lamBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamBody (by rw [hn]; exact hc) (ih hry)
  | piDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piDom (by rw [hn]; exact hc) (ih hrx)
  | piBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piBody (by rw [hn]; exact hc) (ih hry)
  | letTy h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letTy (by rw [hn]; exact hc) (ih hrx)
  | letVal h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letVal (by rw [hn]; exact hc) (ih hry)
  | letBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letBody (by rw [hn]; exact hc) (ih hrz)

theorem cTermNames_sub {node node' : U32 → Option expr_ast.Node}
    (hsub : ∀ e x, node e = some x → node' e = some x) {e c : U32} (h : CTermNames node e c) :
    CTermNames node' e c := by
  induction h with
  | const hc => exact .const (hsub _ _ hc)
  | projOwner hc => exact .projOwner (hsub _ _ hc)
  | projRecv hc _ ih => exact .projRecv (hsub _ _ hc) ih
  | appL hc _ ih => exact .appL (hsub _ _ hc) ih
  | appR hc _ ih => exact .appR (hsub _ _ hc) ih
  | lamDom hc _ ih => exact .lamDom (hsub _ _ hc) ih
  | lamBody hc _ ih => exact .lamBody (hsub _ _ hc) ih
  | piDom hc _ ih => exact .piDom (hsub _ _ hc) ih
  | piBody hc _ ih => exact .piBody (hsub _ _ hc) ih
  | letTy hc _ ih => exact .letTy (hsub _ _ hc) ih
  | letVal hc _ ih => exact .letVal (hsub _ _ hc) ih
  | letBody hc _ ih => exact .letBody (hsub _ _ hc) ih

theorem cTermNames_back (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {c : U32}, CTermNames node' e c → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      CTermNames node e c := by
  intro e c h
  induction h with
  | const h0 => intro raw hr; exact .const (by rw [hn]; exact node_old hx hn hr h0)
  | projOwner h0 => intro raw hr; exact .projOwner (by rw [hn]; exact node_old hx hn hr h0)
  | projRecv h0 _ ih =>
    intro raw hr
    have hc := node_old hx hn hr h0
    obtain ⟨rx, -, hrx⟩ := raw_inv hc hr
    exact .projRecv (by rw [hn]; exact hc) (ih hrx)
  | appL h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appL (by rw [hn]; exact hc) (ih hrx)
  | appR h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appR (by rw [hn]; exact hc) (ih hry)
  | lamDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamDom (by rw [hn]; exact hc) (ih hrx)
  | lamBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamBody (by rw [hn]; exact hc) (ih hry)
  | piDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piDom (by rw [hn]; exact hc) (ih hrx)
  | piBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piBody (by rw [hn]; exact hc) (ih hry)
  | letTy h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letTy (by rw [hn]; exact hc) (ih hrx)
  | letVal h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letVal (by rw [hn]; exact hc) (ih hry)
  | letBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letBody (by rw [hn]; exact hc) (ih hrz)

theorem cTermHasStr_back (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32}, CTermHasStr node' e  → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      CTermHasStr node e  := by
  intro e h
  induction h with
  | str h0 => intro raw hr; exact .str (by rw [hn]; exact node_old hx hn hr h0)
  | projRecv h0 _ ih =>
    intro raw hr
    have hc := node_old hx hn hr h0
    obtain ⟨rx, -, hrx⟩ := raw_inv hc hr
    exact .projRecv (by rw [hn]; exact hc) (ih hrx)
  | appL h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appL (by rw [hn]; exact hc) (ih hrx)
  | appR h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appR (by rw [hn]; exact hc) (ih hry)
  | lamDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamDom (by rw [hn]; exact hc) (ih hrx)
  | lamBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamBody (by rw [hn]; exact hc) (ih hry)
  | piDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piDom (by rw [hn]; exact hc) (ih hrx)
  | piBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piBody (by rw [hn]; exact hc) (ih hry)
  | letTy h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letTy (by rw [hn]; exact hc) (ih hrx)
  | letVal h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letVal (by rw [hn]; exact hc) (ih hry)
  | letBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letBody (by rw [hn]; exact hc) (ih hrz)

/-- A clean term stays clean over a larger node arena in which it still decodes. -/
theorem CleanTerm.mono_nodes {W W' : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {e : U32} {raw : RawTerm}
    (h : CleanTerm W S_new F_ok e) (hx : ∀ e n, W.node e = some n → W'.node e = some n)
    (hn : ∀ e, W.node e = nodes e.val) (hr : RawTermDenotes nodes e raw) (hknown : W'.known = W.known) :
    CleanTerm W' S_new F_ok e := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc => h1 c (cTermNames_back hx hn hc hr), fun i hi => h2 i (cTermFrees_back hx hn hi hr),
    fun hs => ?_⟩
  have := h3 (cTermHasStr_back hx hn hs hr)
  unfold StringKnownClean at this ⊢
  rw [hknown]
  exact this

end


/-! ### Cleanliness without new names -/

theorem stringKnownClean_none (W : World) : StringKnownClean W (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem knownClean_none (W : World) : KnownClean W (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Without new names, a term is clean when its free variables are allowed. -/
theorem cleanTerm_none_iff {W : World} {F_ok : Nat → Prop} {e : U32} :
    CleanTerm W (fun _ => false) F_ok e ↔ ∀ i, CTermFrees W.node e i → F_ok i :=
  ⟨fun h => h.2.1, fun h => ⟨fun _ _ => rfl, h, fun _ => stringKnownClean_none W⟩⟩

theorem noFrees_of_closed {en : nbe.Engine} {e : U32} (hc : TermClosed en.t e) :
    ∀ i, ¬ CTermFrees (engineWorld en).node e i := by
  obtain ⟨raw, hr, h0⟩ := hc
  exact (freeBound_zero_iff_noFrees (fun _ => rfl) hr).mp h0

private theorem noFree_of_raw {N : Nat → Option expr_ast.Node} {e : U32} {raw : RawTerm}
    (den : RawTermDenotes N e raw) (closed : ∀ i, ¬ CTermFrees (fun u => N u.val) e i) :
    Layered.Nbe.NoFree (fun u => N u.val) e := by
  induction den with
  | bound cell => exact .bound cell
  | free cell => exact (closed _ (.free cell)).elim
  | sort cell => exact .sort cell
  | const cell => exact .const cell
  | app cell _ _ ihF ihA =>
    exact .app cell (ihF fun i h => closed i (.appL cell h)) (ihA fun i h => closed i (.appR cell h))
  | lam cell _ _ ihD ihB =>
    exact .lam cell (ihD fun i h => closed i (.lamDom cell h)) (ihB fun i h => closed i (.lamBody cell h))
  | pi cell _ _ ihD ihB =>
    exact .pi cell (ihD fun i h => closed i (.piDom cell h)) (ihB fun i h => closed i (.piBody cell h))
  | letE cell _ _ _ ihT ihV ihB =>
    exact .letE cell (ihT fun i h => closed i (.letTy cell h)) (ihV fun i h => closed i (.letVal cell h))
      (ihB fun i h => closed i (.letBody cell h))
  | proj cell _ ih => exact .proj cell (ih fun i h => closed i (.projRecv cell h))
  | natLit cell => exact .nat cell
  | strLit cell => exact .str cell

/-- A closed term has no free locals in its physical expression tree. -/
theorem TermClosed.noFree {t : term.Terms} {e : U32} (closed : TermClosed t e) :
    Layered.Nbe.NoFree (fun u => termCell t.scope u.val) e := by
  obtain ⟨raw, den, bound⟩ := closed
  exact noFree_of_raw den ((freeBound_zero_iff_noFrees (fun _ => rfl) den).mp bound)

/-- The world of an engine whose rows are closed is closed under its own rows without new names. -/
theorem worldSubClosed_engine {en : nbe.Engine} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK en.t en.env ctx rows) : WorldSubClosed (engineWorld en) (engineWorld en) (fun _ => false) where
  node_eq := rfl
  srcLevel_eq := rfl
  level_eq := rfl
  known_eq := rfl
  natOp_eq := rfl
  authorized_clean := fun _ _ => Iff.rfl
  decl_clean := fun _ _ => rfl
  decl_new := fun _ h => by cases h
  row_closed := fun _ _ _ _ _ => rfl
  decl_ty_clean := fun n d hd => by
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact cleanTerm_none_iff.mpr fun i hi => (noFrees_of_closed (hE.tyClosed n d' hr) i hi).elim
  decl_def_clean := fun n d val hints hd _ hk => by
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact cleanTerm_none_iff.mpr fun i hi => (noFrees_of_closed (hE.valueClosed n d' val hints hr hk).toTermClosed i hi).elim
  decl_rec_clean := fun n d np ni nm nmin rules k ind r hd hk hm => by
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact cleanTerm_none_iff.mpr fun i hi =>
      (noFrees_of_closed (hE.rhsClosed n d' np ni nm nmin rules k ind r hr hk hm) i hi).elim

/-! ### Cleanliness for more allowed free locals -/

mutual
theorem CleanHead.mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {h : CHead}, CleanHead W S_new F₁ h → CleanHead W S_new F₂ h
  | .rigid _ _, h => CleanVal.mono_free hsub h
  | .loc _ _ _ _, ⟨h1, h2, h3⟩ => ⟨hsub _ h1, CleanVal.mono_free hsub h2, fun e he => (h3 e he).mono_free hsub⟩
  | .const _ _ _, h => h
  | .proj _ _ _, ⟨h1, h2⟩ => ⟨h1, CleanVal.mono_free hsub h2⟩
  | .stuck _, h => CleanVal.mono_free hsub h
  | .letVal _ _, ⟨hv, hty⟩ => ⟨CleanVal.mono_free hsub hv, CleanVal.mono_free hsub hty⟩

theorem CleanVal.mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {v : CVal}, CleanVal W S_new F₁ v → CleanVal W S_new F₂ v
  | .neutral _ _, ⟨h1, h2⟩ => ⟨CleanHead.mono_free hsub h1, CleanSpine.mono_free hsub h2⟩
  | .lam _ (.mk _ cs) _, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.mono_free hsub, h2.mono_free hsub, CleanCellsFor.mono_free hsub (cs := cs) h3,
        CleanCellsFor.mono_free hsub (cs := cs) h4⟩
  | .pi _ (.mk _ cs) _, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.mono_free hsub, h2.mono_free hsub, CleanCellsFor.mono_free hsub (cs := cs) h3,
        CleanCellsFor.mono_free hsub (cs := cs) h4⟩
  | .lamType _ (.mk _ cs) _, ⟨h1, h2, h3⟩ =>
      ⟨CleanVal.mono_free hsub h1, h2.mono_free hsub, CleanCellsFor.mono_free hsub (cs := cs) h3⟩
  | .sort _, _ => trivial
  | .nat _, _ => trivial
  | .str _, h => h
  | .unused, _ => trivial

theorem CleanSpine.mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {xs : List CVal}, CleanSpine W S_new F₁ xs → CleanSpine W S_new F₂ xs
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨CleanVal.mono_free hsub h1, CleanSpine.mono_free hsub h2⟩

theorem CleanCellsFor.mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
      CleanCellsFor W S_new F₁ P k cs → CleanCellsFor W S_new F₂ P k cs
  | _, [], _ => trivial
  | _, none :: cs, h => CleanCellsFor.mono_free hsub (cs := cs) h
  | _, some _ :: cs, ⟨h1, h2⟩ =>
      ⟨fun hp => CleanVal.mono_free hsub (h1 hp), CleanCellsFor.mono_free hsub (cs := cs) h2⟩
end

/-- The locals of context `c` in `T` whose indices are allowed have clean types and values. -/
def LocalsClean (W : World) (T : LocalTable) (c : Nat) (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  ∀ lid l, T c lid = some l → F_ok l.index →
    CleanVal W S_new F_ok l.ty ∧ ∀ e, l.value = some e → CleanTerm W S_new F_ok e

/-- A world closed under its rows without the names `S_new`, whose known constants avoid `S_new`, with
a local table whose locals of context `c` with allowed indices are clean. -/
def CleanWorld (W : World) (T : LocalTable) (c : Nat) (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  WorldSubClosed (maskWorld W S_new) W S_new ∧ KnownClean W S_new ∧ LocalsClean W T c S_new F_ok

/-- A replayed judgment on clean inputs has clean outputs. -/
theorem clean_out {W : World} {T : LocalTable} {Δ : Ctx} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    (hW : CleanWorld W T Δ.context S_new F_ok) {f : Form}
    (h : Replays W T Δ f) (hin : CleanInputs W S_new F_ok f) : CleanOutputs W S_new F_ok f :=
  (cleanOutputs_maskWorld W S_new F_ok f).mp
    (replays_strengthen_stage1 (W₀ := maskWorld W S_new) (T₀ := fun c lid => (T c lid).map (maskLocal W S_new F_ok))
      hW.1 hW.2.1 ⟨fun lid l hl _ => by simp [hl, maskLocal_maskWorld],
        fun lid l hl hf => cleanVal_maskWorld.mpr (hW.2.2 lid l hl hf).1,
        fun lid l e hl hf hv => (hW.2.2 lid l hl hf).2 e hv⟩ h
      ((cleanInputs_maskWorld W S_new F_ok f).mpr hin)).1

/-- A judgment with evidence in an earlier world and local table has clean outputs in a later clean
world on clean inputs. -/
theorem clean_out_ev {W₀ W : World} {T₀ T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {S_new : U32 → Bool}
    {F_ok : Nat → Prop} {f : Form} (hev : Evidence W₀ T₀ o f) (ho : o.Allows Δ) (hX : WorldExtends W₀ W)
    (hT : LocalTable.Grows T₀ T) (hW : CleanWorld W T Δ.context S_new F_ok)
    (hin : CleanInputs W S_new F_ok f) : CleanOutputs W S_new F_ok f :=
  clean_out hW ((Evidence.replays hev ho).mono hX hT) hin

/-- What a term node needs to be clean given its children. -/
def TermNodeClean (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : expr_ast.Node → Prop
  | .Free v => F_ok v.val
  | .Const c _ => S_new c = false
  | .Proj o _ r => S_new o = false ∧ CleanTerm W S_new F_ok r
  | .App f a => CleanTerm W S_new F_ok f ∧ CleanTerm W S_new F_ok a
  | .Lam d b => CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b
  | .Pi d b => CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b
  | .Let t v b => CleanTerm W S_new F_ok t ∧ CleanTerm W S_new F_ok v ∧ CleanTerm W S_new F_ok b
  | .Str _ => StringKnownClean W S_new
  | _ => True

theorem CleanTerm.of_node {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {x : U32}
    {n : expr_ast.Node} (hx : W.node x = some n) (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok x := by
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun hs => ?_⟩
  · cases hc with
    | const h0 => rw [hx] at h0; cases h0; exact h
    | projOwner h0 => rw [hx] at h0; cases h0; exact h.1
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2.1 _ hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs =>
      rw [hx] at h0; cases h0; exact h.1.1 _ hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.1 _ hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.1 _ hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 _ hs
  · cases hi with
    | free h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 _ hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs =>
      rw [hx] at h0; cases h0; exact h.1.2.1 _ hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 _ hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.2.1 _ hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2.1 _ hs
  · cases hs with
    | str h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2 hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs =>
      rw [hx] at h0; cases h0; exact h.1.2.2 hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2 hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.2.2 hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2.2 hs

/-- A term node structurally equal to a clean node is clean. -/
theorem CleanTerm.of_same {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {x : U32}
    {old n : expr_ast.Node} (hx : W.node x = some old) (hs : NodeSame old n) (h : TermNodeClean W S_new F_ok n) :
    CleanTerm W S_new F_ok x := by
  refine CleanTerm.of_node hx ?_
  cases old <;> cases n <;> simp_all [NodeSame, TermNodeClean]

/-! ### Scoped engine locals -/

/-- A raw term mentions only the locals `i` with `F i` before `k`. -/
def RawScoped (nodes : scope_backend.Storage) (e : U32) (F : Nat → Prop) : Prop :=
  ∃ raw, RawTermDenotes (termCell nodes) e raw ∧ ∀ i, FreeIn i raw → F i.val

/-- The engine locals at indices allowed by `F` have types and values that mention only earlier allowed
locals. -/
def LocalsScoped (nodes : scope_backend.Storage) (locals : List (U32 × Option U32))
    (F : Nat → Prop) : Prop :=
  ∀ k ty val, locals[k]? = some (ty, val) → F k →
    RawScoped nodes ty (fun i => F i ∧ i < k) ∧ ∀ e, val = some e → RawScoped nodes e (fun i => F i ∧ i < k)

theorem RawScoped.clean {en : nbe.Engine} {e : U32} {F : Nat → Prop} (h : RawScoped en.t.scope e F) :
    CleanTerm (engineWorld en) (fun _ => false) F e := by
  obtain ⟨raw, hr, hf⟩ := h
  refine cleanTerm_none_iff.mpr fun i hi => ?_
  obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees (fun _ => rfl) hi hr
  exact hf v hv

theorem RawScoped.mono {nodes nodes' : scope_backend.Storage} {e : U32} {F F' : Nat → Prop}
    (h : RawScoped nodes e F) (hx : TermArenasExtend nodes nodes') (hF : ∀ i, F i → F' i) :
    RawScoped nodes' e F' := by
  obtain ⟨raw, hr, hf⟩ := h
  exact ⟨raw, hr.mono hx.cells, fun i hi => hF _ (hf i hi)⟩
theorem RawScoped.of_closed {t : term.Terms} {N : scope_backend.Storage} {e : U32}
    {F : Nat → Prop} (h : TermClosed t e) (hx : TermArenasExtend t.scope N) : RawScoped N e F := by
  obtain ⟨raw, hr, h0⟩ := h
  exact ⟨raw, hr.mono hx.cells, fun i hi => (freeBound_eq_zero_iff.mp h0 i hi).elim⟩
theorem RawScoped.of_raw {nodes : scope_backend.Storage} {e : U32} {raw : RawTerm} {F : Nat → Prop}
    (h : RawScoped nodes e F) (hr : RawTermDenotes (termCell nodes) e raw) : ∀ i, FreeIn i raw → F i.val := by
  obtain ⟨raw', hr', hf⟩ := h
  rw [RawTermDenotes.functional hr hr']
  exact hf

/-- A clean term of an engine's world that decodes is scoped. -/
theorem RawScoped.of_clean {en : nbe.Engine} {e : U32} {raw : RawTerm} {F : Nat → Prop}
    (hr : RawTermDenotes (termCell en.t.scope) e raw) (h : CleanTerm (engineWorld en) (fun _ => false) F e) :
    RawScoped en.t.scope e F :=
  ⟨raw, hr, fun _ hi => cleanTerm_none_iff.mp h _ (cTermFrees_of_freeIn (fun _ => rfl) hr hi)⟩

theorem LocalsScoped.grow {a b : scope_backend.Storage} {L L' : List (U32 × Option U32)}
    {F : Nat → Prop} (h : LocalsScoped a L F) (hx : TermArenasExtend a b) (hl : ∃ added, L' = L ++ added)
    (hF : ∀ i, F i → i < L.length) : LocalsScoped b L' F := by
  obtain ⟨added, rfl⟩ := hl
  intro k ty val hk hFk
  have hkl := hF k hFk
  rw [List.getElem?_append_left hkl] at hk
  obtain ⟨h1, h2⟩ := h k ty val hk hFk
  exact ⟨h1.mono hx (fun _ h => h), fun e he => (h2 e he).mono hx (fun _ h => h)⟩

theorem LocalsScoped.push {a : scope_backend.Storage} {L : List (U32 × Option U32)}
    {F : Nat → Prop} {ty : U32} (h : LocalsScoped a L F) (hF : ∀ i, F i → i < L.length)
    (hty : RawScoped a ty F) : LocalsScoped a (L ++ [(ty, none)]) (fun i => F i ∨ i = L.length) := by
  intro k ty' val hk hFk
  by_cases hkl : k < L.length
  · rw [List.getElem?_append_left hkl] at hk
    have hFk' : F k := hFk.resolve_right (by omega)
    obtain ⟨h1, h2⟩ := h k ty' val hk hFk'
    have hm : ∀ i, (F i ∧ i < k) → (F i ∨ i = L.length) ∧ i < k := fun i hi => ⟨.inl hi.1, hi.2⟩
    exact ⟨h1.mono (TermArenasExtend.refl _) hm, fun e he => (h2 e he).mono (TermArenasExtend.refl _) hm⟩
  · rw [List.getElem?_append_right (by omega)] at hk
    have hk0 : k - L.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simp at this
      omega
    rw [hk0] at hk
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hkL : k = L.length := by omega
    subst hkL
    refine ⟨hty.mono (TermArenasExtend.refl _) fun i hi => ⟨.inl hi, hF i hi⟩, fun e he => by cases he⟩
/-! ### Scoped telescopes -/

/-- Each binder's domain of a telescope mentions only the allowed locals and the binders before it. -/
def TeleScoped (F : Nat → Prop) : List (U32 × RawTerm) → Prop
  | [] => True
  | q :: qs => (∀ i, FreeIn i q.2 → F i.val) ∧ TeleScoped (fun i => F i ∨ i = q.1.val) qs

/-- The allowed locals and the binders of a telescope. -/
def addQs (F : Nat → Prop) (qs : List (U32 × RawTerm)) (i : Nat) : Prop := F i ∨ ∃ q ∈ qs, q.1.val = i

theorem TeleScoped.mono : ∀ {F F' : Nat → Prop} {qs : List (U32 × RawTerm)}, TeleScoped F qs →
    (∀ i, F i → F' i) → TeleScoped F' qs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, ⟨hq, hqs⟩, hF =>
    ⟨fun i hi => hF _ (hq i hi), TeleScoped.mono hqs fun i hi => hi.imp (hF i) id⟩

theorem TeleScoped.append : ∀ {F : Nat → Prop} {qs rs : List (U32 × RawTerm)}, TeleScoped F qs →
    TeleScoped (addQs F qs) rs → TeleScoped F (qs ++ rs)
  | _, [], _, _, hr => hr.mono fun i hi => hi.resolve_right (by simp)
  | _, q :: qs, _, ⟨hq, hqs⟩, hr => ⟨hq, TeleScoped.append hqs (hr.mono fun i hi => by
      rcases hi with hi | ⟨p, hp, rfl⟩
      · exact .inl (.inl hi)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl (.inr rfl)
        · exact .inr ⟨p, hp, rfl⟩)⟩

theorem TeleScoped.take : ∀ {F : Nat → Prop} {qs : List (U32 × RawTerm)} (n : Nat), TeleScoped F qs →
    TeleScoped F (qs.take n)
  | _, [], n, _ => by cases n <;> trivial
  | _, _ :: _, 0, _ => trivial
  | _, _ :: _, n + 1, ⟨hq, hqs⟩ => ⟨hq, TeleScoped.take n hqs⟩

theorem addQs_cons {F : Nat → Prop} {q : U32 × RawTerm} {qs : List (U32 × RawTerm)} {i : Nat}
    (h : addQs (fun i => F i ∨ i = q.1.val) qs i) : addQs F (q :: qs) i := by
  rcases h with (h | rfl) | ⟨p, hp, rfl⟩
  · exact .inl h
  · exact .inr ⟨q, List.mem_cons_self, rfl⟩
  · exact .inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

theorem addQs_nil (F : Nat → Prop) : addQs F ([] : List (U32 × RawTerm)) = F :=
  funext fun i => propext ⟨fun h => h.resolve_right (by simp), .inl⟩

theorem addQs_cons_eq (F : Nat → Prop) (q : U32 × RawTerm) (qs : List (U32 × RawTerm)) :
    addQs (fun i => F i ∨ i = q.1.val) qs = addQs F (q :: qs) := by
  refine funext fun i => propext ⟨addQs_cons, fun h => ?_⟩
  rcases h with h | ⟨p, hp, rfl⟩
  · exact .inl (.inl h)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl (.inr rfl)
    · exact .inr ⟨p, hp, rfl⟩

/-- Binding a scoped telescope over a body that mentions only its binders and the allowed locals
leaves only allowed locals. -/
theorem bindRaw_scoped {lam : Bool} : ∀ {F : Nat → Prop} {qs : List (U32 × RawTerm)} {b : RawTerm},
    TeleScoped F qs → (∀ i, FreeIn i b → addQs F qs i.val) → ∀ i, FreeIn i (bindRaw lam qs b) → F i.val
  | _, [], _, _, hb, i, h => (hb i h).resolve_right (by simp)
  | F, q :: qs, b, ⟨hq, hqs⟩, hb, i, h => by
    simp only [bindRaw, List.foldr_cons] at h
    rcases freeIn_binderRaw h with h | h
    · exact hq i h
    · obtain ⟨h1, h2⟩ := freeIn_close h
      have hb' : ∀ j, FreeIn j b → addQs (fun i => F i ∨ i = q.1.val) qs j.val := fun j hj => by
        rcases hb j hj with hj | ⟨p, hp, hpj⟩
        · exact .inl (.inl hj)
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact .inl (.inr hpj.symm)
          · exact .inr ⟨p, hp, hpj⟩
      rcases bindRaw_scoped (lam := lam) hqs hb' i h1 with h | h
      · exact h
      · exact absurd (UScalar.eq_of_val_eq h) h2

/-- Without new names, the world of an engine whose locals are scoped is clean for its ghost locals. -/
theorem cleanWorld_of_scoped {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {F : Nat → Prop} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hs : LocalsScoped en.t.scope en.locals.val F) :
    CleanWorld (engineWorld en) G.locals Δ.context (fun _ => false) F := by
  have hsub := (worldSubClosed_engine ho.env).masked
  have hkn := knownClean_none (engineWorld en)
  have hk : ∀ k, ∀ lid l, G.locals Δ.context lid = some l → l.index = k → F k →
      CleanVal (engineWorld en) (fun _ => false) (fun i => F i ∧ i < k) l.ty ∧
        ∀ e, l.value = some e → CleanTerm (engineWorld en) (fun _ => false) (fun i => F i ∧ i < k) e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro lid l hl hlk hFk
      obtain ⟨tyExpr, hget, hev⟩ := hinv.extra.openLocals lid l hl
      rw [hlk] at hget
      obtain ⟨hty, hval⟩ := hs k tyExpr l.value hget hFk
      have hW : CleanWorld (engineWorld en) G.locals Δ.context (fun _ => false) (fun i => F i ∧ i < k) := by
        refine ⟨hsub, hkn, fun lid' l' hl' hF' => ?_⟩
        obtain ⟨h1, h2⟩ := ih l'.index hF'.2 lid' l' hl' rfl hF'.1
        have hm : ∀ i, (F i ∧ i < l'.index) → F i ∧ i < k := fun i hi => ⟨hi.1, by omega⟩
        exact ⟨CleanVal.mono_free hm h1, fun e he => (h2 e he).mono_free hm⟩
      exact ⟨clean_out hW (Evidence.replays hev rfl) ⟨cleanEnvFor_empty _ _ _ _, hty.clean⟩,
        fun e he => (hval e he).clean⟩
  refine ⟨hsub, hkn, fun lid l hl hF => ?_⟩
  obtain ⟨h1, h2⟩ := hk _ lid l hl rfl hF
  exact ⟨CleanVal.mono_free (fun i hi => hi.1) h1, fun e he => (h2 e he).mono_free (fun i hi => hi.1)⟩


end Layered.Check

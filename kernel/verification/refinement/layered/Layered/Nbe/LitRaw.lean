import Layered.Nbe.LitModes
import LeapRefinement.Terms.Arena
import LeapRefinement.Terms.Subst

/-!
# Literals and free variables of decoded terms

A node DAG that decodes to a raw term reaches a gated literal or a free variable only where the raw term has one,
so the literal-free modes of `Derives` follow from facts about decoded raw terms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms

namespace Layered.Nbe

/-- Raw term `r` has a literal of a gated kind. -/
def RawHasLit (g : LitGate) : RawTerm → Prop
  | .natLit _ => g.nat = true
  | .strLit _ => g.str = true
  | .app f a => RawHasLit g f ∨ RawHasLit g a
  | .lam t b => RawHasLit g t ∨ RawHasLit g b
  | .pi t b => RawHasLit g t ∨ RawHasLit g b
  | .letE t v b => RawHasLit g t ∨ RawHasLit g v ∨ RawHasLit g b
  | .proj _ _ s => RawHasLit g s
  | _ => False

/-- Raw term `r` has the free variable `i`. -/
def RawFree : RawTerm → Nat → Prop
  | .free fv, i => fv.val = i
  | .app f a, i => RawFree f i ∨ RawFree a i
  | .lam t b, i => RawFree t i ∨ RawFree b i
  | .pi t b, i => RawFree t i ∨ RawFree b i
  | .letE t v b, i => RawFree t i ∨ RawFree v i ∨ RawFree b i
  | .proj _ _ s, i => RawFree s i
  | _, _ => False

section
variable {nodes : Nat → Option expr_ast.Node}

theorem RawTermDenotes.hasLit {g : LitGate} {e : Std.U32} {raw : RawTerm} (h : RawTermDenotes nodes e raw) :
    TermHasLit (fun x => nodes x.val) g e → RawHasLit g raw := by
  induction h with
  | bound hn | free hn | sort hn | const hn =>
    intro ht; cases ht <;> simp_all
  | natLit hn =>
    intro ht; cases ht <;> simp_all [RawHasLit]
  | strLit hn =>
    intro ht; cases ht <;> simp_all [RawHasLit]
  | app hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | appL h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | appR h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | lam hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | lamDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | lamBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | pi hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | piDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | piBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | letE hn _ _ _ ih1 ih2 ih3 =>
    intro ht
    cases ht with
    | letTy h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | letVal h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inl (ih2 ht'))
    | letBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inr (ih3 ht'))
    | _ => simp_all
  | proj hn _ ih =>
    intro ht
    cases ht with
    | projRecv h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Proj.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact ih ht'
    | _ => simp_all

theorem RawTermDenotes.termFree {e : Std.U32} {raw : RawTerm} {i : Nat} (h : RawTermDenotes nodes e raw) :
    TermFree (fun x => nodes x.val) e i → RawFree raw i := by
  induction h with
  | free hn =>
    intro ht
    cases ht with
    | free h' => simp only [hn, Option.some.injEq, expr_ast.Node.Free.injEq] at h'; subst h'; rfl
    | _ => simp_all
  | bound hn | sort hn | const hn | natLit hn | strLit hn =>
    intro ht; cases ht <;> simp_all
  | app hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | appL h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | appR h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | lam hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | lamDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | lamBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | pi hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | piDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | piBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | letE hn _ _ _ ih1 ih2 ih3 =>
    intro ht
    cases ht with
    | letTy h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | letVal h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inl (ih2 ht'))
    | letBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inr (ih3 ht'))
    | _ => simp_all
  | proj hn _ ih =>
    intro ht
    cases ht with
    | projRecv h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Proj.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact ih ht'
    | _ => simp_all

/-- A term decoding to a raw term without gated literals, whose free variables lie in `F`, is literal-free. -/
theorem RawTermDenotes.litTerm {W : World} {g : LitGate} {F : Nat → Prop} {e : Std.U32} {raw : RawTerm}
    (hn : ∀ x, W.node x = nodes x.val) (h : RawTermDenotes nodes e raw) (hl : ¬ RawHasLit g raw)
    (hf : ∀ i, RawFree raw i → F i) : LitTerm W g F e := by
  have hW : W.node = fun x => nodes x.val := funext hn
  refine ⟨fun ht => hl (RawTermDenotes.hasLit h (by rw [← hW]; exact ht)),
    fun i hi => hf i (RawTermDenotes.termFree h (by rw [← hW]; exact hi))⟩

end

section Subst
variable {g : LitGate}

theorem RawHasLit.shift {c a : Nat} : ∀ {r : RawTerm}, RawHasLit g (r.shift c a) → RawHasLit g r
  | .bound _, h | .free _, h | .sort _, h | .const .., h => by simp [RawTerm.shift, RawHasLit] at h
  | .natLit _, h | .strLit _, h => h
  | .app f x, h => by
    simp only [RawTerm.shift, RawHasLit] at h ⊢
    exact h.imp RawHasLit.shift RawHasLit.shift
  | .lam t b, h | .pi t b, h => by
    simp only [RawTerm.shift, RawHasLit] at h ⊢
    exact h.imp RawHasLit.shift RawHasLit.shift
  | .letE t v b, h => by
    simp only [RawTerm.shift, RawHasLit] at h ⊢
    exact h.imp RawHasLit.shift (Or.imp RawHasLit.shift RawHasLit.shift)
  | .proj .., h => by simp only [RawTerm.shift, RawHasLit] at h ⊢; exact RawHasLit.shift h

theorem RawFree.shift {c a i : Nat} : ∀ {r : RawTerm}, RawFree (r.shift c a) i → RawFree r i
  | .bound _, h | .sort _, h | .const .., h | .natLit _, h | .strLit _, h => by simp [RawTerm.shift, RawFree] at h
  | .free _, h => h
  | .app f x, h => by
    simp only [RawTerm.shift, RawFree] at h ⊢
    exact h.imp RawFree.shift RawFree.shift
  | .lam t b, h | .pi t b, h => by
    simp only [RawTerm.shift, RawFree] at h ⊢
    exact h.imp RawFree.shift RawFree.shift
  | .letE t v b, h => by
    simp only [RawTerm.shift, RawFree] at h ⊢
    exact h.imp RawFree.shift (Or.imp RawFree.shift RawFree.shift)
  | .proj .., h => by simp only [RawTerm.shift, RawFree] at h ⊢; exact RawFree.shift h

/-- Substituting literal-free arguments adds no literal. -/
theorem RawHasLit.substBlock {args : List RawTerm} (hargs : ∀ x ∈ args, ¬ RawHasLit g x) :
    ∀ {r : RawTerm} {d : Nat}, RawHasLit g (r.substBlock args d) → RawHasLit g r
  | .bound i, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawHasLit] at h
    · split at h
      · exact absurd (RawHasLit.shift h) (hargs _ (List.getElem_mem _))
      · simp [RawHasLit] at h
  | .free _, _, h | .sort _, _, h | .const .., _, h => by simp [RawTerm.substBlock, RawHasLit] at h
  | .natLit _, _, h | .strLit _, _, h => h
  | .app f x, _, h => by
    simp only [RawTerm.substBlock, RawHasLit] at h ⊢
    exact h.imp (RawHasLit.substBlock hargs) (RawHasLit.substBlock hargs)
  | .lam t b, _, h | .pi t b, _, h => by
    simp only [RawTerm.substBlock, RawHasLit] at h ⊢
    exact h.imp (RawHasLit.substBlock hargs) (RawHasLit.substBlock hargs)
  | .letE t v b, _, h => by
    simp only [RawTerm.substBlock, RawHasLit] at h ⊢
    exact h.imp (RawHasLit.substBlock hargs) (Or.imp (RawHasLit.substBlock hargs) (RawHasLit.substBlock hargs))
  | .proj .., _, h => by simp only [RawTerm.substBlock, RawHasLit] at h ⊢; exact RawHasLit.substBlock hargs h

/-- A free variable after substitution is one of the term's or one of the arguments'. -/
theorem RawFree.substBlock {args : List RawTerm} {i : Nat} :
    ∀ {r : RawTerm} {d : Nat}, RawFree (r.substBlock args d) i → RawFree r i ∨ ∃ x ∈ args, RawFree x i
  | .bound j, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawFree] at h
    · split at h
      · exact .inr ⟨_, List.getElem_mem _, RawFree.shift h⟩
      · simp [RawFree] at h
  | .free _, _, h => .inl (by simpa [RawTerm.substBlock] using h)
  | .sort _, _, h | .const .., _, h | .natLit _, _, h | .strLit _, _, h => by
    simp [RawTerm.substBlock, RawFree] at h
  | .app f x, _, h => by
    simp only [RawTerm.substBlock, RawFree] at h
    rcases h with h | h
    · exact (RawFree.substBlock (r := f) h).imp .inl id
    · exact (RawFree.substBlock (r := x) h).imp .inr id
  | .lam t b, _, h => by
    simp only [RawTerm.substBlock, RawFree] at h
    rcases h with h | h
    · exact (RawFree.substBlock (r := t) h).imp .inl id
    · exact (RawFree.substBlock (r := b) h).imp .inr id
  | .pi t b, _, h => by
    simp only [RawTerm.substBlock, RawFree] at h
    rcases h with h | h
    · exact (RawFree.substBlock (r := t) h).imp .inl id
    · exact (RawFree.substBlock (r := b) h).imp .inr id
  | .letE t v b, _, h => by
    simp only [RawTerm.substBlock, RawFree] at h
    rcases h with h | h | h
    · exact (RawFree.substBlock (r := t) h).imp .inl id
    · exact (RawFree.substBlock (r := v) h).imp (fun h => .inr (.inl h)) id
    · exact (RawFree.substBlock (r := b) h).imp (fun h => .inr (.inr h)) id
  | .proj _ _ s', _, h => by simp only [RawTerm.substBlock, RawFree] at h; exact RawFree.substBlock (r := s') h

end Subst

section Mono
variable {W : World} {g : LitGate} {F F' : Nat → Prop}

theorem LitTerm.mono (hF : ∀ i, F i → F' i) {e : Std.U32} (h : LitTerm W g F e) : LitTerm W g F' e :=
  ⟨h.1, fun i hi => hF i (h.2 i hi)⟩

mutual
theorem LitHead.mono (hF : ∀ i, F i → F' i) : ∀ {h : CHead}, LitHead W g F h → LitHead W g F' h
  | .rigid _ ty, h => LitVal.mono hF (v := ty) h
  | .loc _ _ ty _, ⟨hi, hty, hv⟩ => ⟨hF _ hi, LitVal.mono hF (v := ty) hty, fun e he => (hv e he).mono hF⟩
  | .const .., _ => trivial
  | .proj _ _ recv, h => LitVal.mono hF (v := recv) h
  | .stuck fn, h => LitVal.mono hF (v := fn) h
  | .letVal v ty, ⟨hv, hty⟩ => ⟨LitVal.mono hF (v := v) hv, LitVal.mono hF (v := ty) hty⟩

theorem LitVal.mono (hF : ∀ i, F i → F' i) : ∀ {v : CVal}, LitVal W g F v → LitVal W g F' v
  | .neutral hd args, ⟨h1, h2⟩ => ⟨LitHead.mono hF (h := hd) h1, LitSpine.mono hF (xs := args) h2⟩
  | .lam _ σ _, ⟨h1, h2, h3, h4⟩ => ⟨h1.mono hF, h2.mono hF, LitEnvFor.mono hF (σ := σ) h3, LitEnvForBody.mono hF (σ := σ) h4⟩
  | .pi _ σ _, ⟨h1, h2, h3, h4⟩ => ⟨h1.mono hF, h2.mono hF, LitEnvFor.mono hF (σ := σ) h3, LitEnvForBody.mono hF (σ := σ) h4⟩
  | .lamType d σ _, ⟨h1, h2, h3⟩ => ⟨LitVal.mono hF (v := d) h1, h2.mono hF, LitEnvForBody.mono hF (σ := σ) h3⟩
  | .sort _, h => h
  | .nat _, h => h
  | .str _, h => h
  | .unused, h => h

theorem LitSpine.mono (hF : ∀ i, F i → F' i) : ∀ {xs : List CVal}, LitSpine W g F xs → LitSpine W g F' xs
  | [], h => h
  | a :: rest, ⟨h1, h2⟩ => ⟨LitVal.mono hF (v := a) h1, LitSpine.mono hF (xs := rest) h2⟩

theorem LitCellsFor.mono (hF : ∀ i, F i → F' i) {P : Nat → Prop} :
    ∀ {k : Nat} {cs : List (Option CVal)}, LitCellsFor W g F P k cs → LitCellsFor W g F' P k cs
  | _, [], h => h
  | _, none :: cs, h => LitCellsFor.mono hF (cs := cs) h
  | _, some a :: cs, ⟨h1, h2⟩ => ⟨fun hp => LitVal.mono hF (v := a) (h1 hp), LitCellsFor.mono hF (cs := cs) h2⟩

theorem LitEnvFor.mono (hF : ∀ i, F i → F' i) {e : Std.U32} :
    ∀ {σ : CEnv}, LitEnvFor W g F e σ → LitEnvFor W g F' e σ
  | .mk _ cs, h => LitCellsFor.mono hF (cs := cs) h

theorem LitEnvForBody.mono (hF : ∀ i, F i → F' i) {b : Std.U32} :
    ∀ {σ : CEnv}, LitEnvForBody W g F b σ → LitEnvForBody W g F' b σ
  | .mk _ cs, h => LitCellsFor.mono hF (cs := cs) h
end

end Mono

section
variable {nodes : Nat → Option expr_ast.Node}

/-- A gated literal of a decoded term is a gated literal of the node DAG. -/
theorem RawTermDenotes.termHasLit {g : LitGate} {e : Std.U32} {raw : RawTerm}
    (h : RawTermDenotes nodes e raw) (hl : RawHasLit g raw) : TermHasLit (fun x => nodes x.val) g e := by
  induction h with
  | bound _ | free _ | sort _ | const _ => exact hl.elim
  | natLit hn => exact .nat hl hn
  | strLit hn => exact .str hl hn
  | app hn _ _ ih1 ih2 => exact hl.elim (fun h => .appL hn (ih1 h)) (fun h => .appR hn (ih2 h))
  | lam hn _ _ ih1 ih2 => exact hl.elim (fun h => .lamDom hn (ih1 h)) (fun h => .lamBody hn (ih2 h))
  | pi hn _ _ ih1 ih2 => exact hl.elim (fun h => .piDom hn (ih1 h)) (fun h => .piBody hn (ih2 h))
  | letE hn _ _ _ ih1 ih2 ih3 =>
    exact hl.elim (fun h => .letTy hn (ih1 h)) (fun h => h.elim (fun h => .letVal hn (ih2 h)) (fun h => .letBody hn (ih3 h)))
  | proj hn _ ih => exact .projRecv hn (ih hl)

end

theorem LitWorld.mono {W : World} {g : LitGate} {F F' : Nat → Prop} (hF : ∀ i, F i → F' i) (h : LitWorld W g F) :
    LitWorld W g F' := fun n d hd =>
  ⟨(h n d hd).1.mono hF, fun v hints hk => ((h n d hd).2.1 v hints hk).mono hF,
    fun np ni nm nmin rules k ind hk r hr => ((h n d hd).2.2 np ni nm nmin rules k ind hk r hr).mono hF⟩


section Off
variable {W : World}

/-- Under the gate that excludes no literal kind and with every free variable allowed, every term, value and
environment is literal-free. -/
theorem TermHasLit.off {node : Std.U32 → Option expr_ast.Node} {e : Std.U32} :
    ¬ TermHasLit node ⟨false, false⟩ e := by
  intro h
  induction h with
  | nat hg _ => cases hg
  | str hg _ => cases hg
  | _ => assumption

theorem LitTerm.off (e : Std.U32) : LitTerm W ⟨false, false⟩ (fun _ => True) e :=
  ⟨TermHasLit.off, fun _ _ => trivial⟩

mutual
theorem LitHead.off : ∀ (h : CHead), LitHead W ⟨false, false⟩ (fun _ => True) h
  | .rigid _ ty => LitVal.off ty
  | .loc _ _ ty _ => ⟨trivial, LitVal.off ty, fun e _ => LitTerm.off e⟩
  | .const .. => trivial
  | .proj _ _ recv => LitVal.off recv
  | .stuck fn => LitVal.off fn
  | .letVal v ty => ⟨LitVal.off v, LitVal.off ty⟩

theorem LitVal.off : ∀ (v : CVal), LitVal W ⟨false, false⟩ (fun _ => True) v
  | .neutral hd args => ⟨LitHead.off hd, LitSpine.off args⟩
  | .lam d σ b => ⟨LitTerm.off d, LitTerm.off b, LitEnvFor.off d σ, LitEnvForBody.off b σ⟩
  | .pi d σ b => ⟨LitTerm.off d, LitTerm.off b, LitEnvFor.off d σ, LitEnvForBody.off b σ⟩
  | .lamType d σ b => ⟨LitVal.off d, LitTerm.off b, LitEnvForBody.off b σ⟩
  | .sort _ => trivial
  | .nat _ => rfl
  | .str _ => rfl
  | .unused => trivial

theorem LitSpine.off : ∀ (xs : List CVal), LitSpine W ⟨false, false⟩ (fun _ => True) xs
  | [] => trivial
  | a :: rest => ⟨LitVal.off a, LitSpine.off rest⟩

theorem LitCellsFor.off (P : Nat → Prop) :
    ∀ (k : Nat) (cs : List (Option CVal)), LitCellsFor W ⟨false, false⟩ (fun _ => True) P k cs
  | _, [] => trivial
  | k, none :: cs => LitCellsFor.off P (k + 1) cs
  | k, some a :: cs => ⟨fun _ => LitVal.off a, LitCellsFor.off P (k + 1) cs⟩

theorem LitEnvFor.off (e : Std.U32) : ∀ (σ : CEnv), LitEnvFor W ⟨false, false⟩ (fun _ => True) e σ
  | .mk _ cs => LitCellsFor.off _ 0 cs

theorem LitEnvForBody.off (b : Std.U32) : ∀ (σ : CEnv), LitEnvForBody W ⟨false, false⟩ (fun _ => True) b σ
  | .mk _ cs => LitCellsFor.off _ 0 cs
end

end Off

section OfNode
variable {W₁ W₂ : World} {g : LitGate} {F : Nat → Prop}

/-- The literal-free modes read a world only through its nodes. -/
theorem TermHasLit.of_node (hn : W₂.node = W₁.node) {e : Std.U32} (h : TermHasLit W₂.node g e) :
    TermHasLit W₁.node g e := hn ▸ h

theorem TermFree.of_node (hn : W₂.node = W₁.node) {e : Std.U32} {i : Nat} (h : TermFree W₂.node e i) :
    TermFree W₁.node e i := hn ▸ h

theorem LitTerm.of_node (hn : W₂.node = W₁.node) {e : Std.U32} (h : LitTerm W₁ g F e) : LitTerm W₂ g F e :=
  ⟨fun ht => h.1 (TermHasLit.of_node hn ht), fun i hi => h.2 i (TermFree.of_node hn hi)⟩

mutual
theorem LitHead.of_node (hn : W₂.node = W₁.node) : ∀ {h : CHead}, LitHead W₁ g F h → LitHead W₂ g F h
  | .rigid _ ty, h => LitVal.of_node hn (v := ty) h
  | .loc _ _ ty _, ⟨hi, hty, hv⟩ => ⟨hi, LitVal.of_node hn (v := ty) hty, fun e he => (hv e he).of_node hn⟩
  | .const .., _ => trivial
  | .proj _ _ recv, h => LitVal.of_node hn (v := recv) h
  | .stuck fn, h => LitVal.of_node hn (v := fn) h
  | .letVal v ty, ⟨hv, hty⟩ => ⟨LitVal.of_node hn (v := v) hv, LitVal.of_node hn (v := ty) hty⟩

theorem LitVal.of_node (hn : W₂.node = W₁.node) : ∀ {v : CVal}, LitVal W₁ g F v → LitVal W₂ g F v
  | .neutral hd args, ⟨h1, h2⟩ => ⟨LitHead.of_node hn (h := hd) h1, LitSpine.of_node hn (xs := args) h2⟩
  | .lam _ σ _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1.of_node hn, h2.of_node hn, LitEnvFor.of_node hn (σ := σ) h3, LitEnvForBody.of_node hn (σ := σ) h4⟩
  | .pi _ σ _, ⟨h1, h2, h3, h4⟩ =>
    ⟨h1.of_node hn, h2.of_node hn, LitEnvFor.of_node hn (σ := σ) h3, LitEnvForBody.of_node hn (σ := σ) h4⟩
  | .lamType d σ _, ⟨h1, h2, h3⟩ =>
    ⟨LitVal.of_node hn (v := d) h1, h2.of_node hn, LitEnvForBody.of_node hn (σ := σ) h3⟩
  | .sort _, h => h
  | .nat _, h => h
  | .str _, h => h
  | .unused, h => h

theorem LitSpine.of_node (hn : W₂.node = W₁.node) : ∀ {xs : List CVal}, LitSpine W₁ g F xs → LitSpine W₂ g F xs
  | [], h => h
  | a :: rest, ⟨h1, h2⟩ => ⟨LitVal.of_node hn (v := a) h1, LitSpine.of_node hn (xs := rest) h2⟩

theorem LitCellsFor.of_node (hn : W₂.node = W₁.node) {P P' : Nat → Prop} (hP : ∀ i, P' i → P i) :
    ∀ {k : Nat} {cs : List (Option CVal)}, LitCellsFor W₁ g F P k cs → LitCellsFor W₂ g F P' k cs
  | _, [], h => h
  | _, none :: cs, h => LitCellsFor.of_node hn hP (cs := cs) h
  | _, some a :: cs, ⟨h1, h2⟩ =>
    ⟨fun hp => LitVal.of_node hn (v := a) (h1 (hP _ hp)), LitCellsFor.of_node hn hP (cs := cs) h2⟩

theorem LitEnvFor.of_node (hn : W₂.node = W₁.node) {e : Std.U32} :
    ∀ {σ : CEnv}, LitEnvFor W₁ g F e σ → LitEnvFor W₂ g F e σ
  | .mk _ cs, h => LitCellsFor.of_node hn (fun _ hi ha => hi ((avoids_world_eq_lit hn).mpr ha)) (cs := cs) h

theorem LitEnvForBody.of_node (hn : W₂.node = W₁.node) {b : Std.U32} :
    ∀ {σ : CEnv}, LitEnvForBody W₁ g F b σ → LitEnvForBody W₂ g F b σ
  | .mk _ cs, h => LitCellsFor.of_node hn (fun _ hi ha => hi ((avoids_world_eq_lit hn).mpr ha)) (cs := cs) h
end

end OfNode

end Layered.Nbe

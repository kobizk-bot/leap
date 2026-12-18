module

public import Model.Inductive.Exposure
meta import Model.ProofParts

/-!
# Partial replacement (`PartialRepl`)

Nested support via partial replacement (`PartialRepl`) on open terms.

- `PartialRepl` on `OpenTerm` (reusing `dexprToOpen`, `openAtDepth`, `dexprOpenAt` from
  `Model.Inductive.Exposure`).
- Structural closure (`refl`, `apps`, `shift`, `substOne`, `abstractOne`), entry from
  `ReplaceBodyAt` (`openAtDepth_abstractParam`, `of_replaceBodyAt`), bidirectional simulation of
  `ExposeStepCanon` (`step_expose_fwd`, `step_expose_bwd`) and `UnannotatesT` (`unannotates_fwd`,
  `unannotates_bwd`), no-`.priv` collapse (`eq_of_no_priv`), and free-variable preservation
  (`scoped`).
- Existential reading and conversion in `defAuxEnv` (`PartialRepl.reads_exists`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Leap.SessionTheory
open Layered.Check (localTeleMap)
open Leap.SessionTheory (SubstEquiv ctxEquiv_refl ctxEquiv_toRight substEquiv_lift substEquiv_extend app_typed_congr canonicalProjTerm_typing_inv)

/-! ### 1. Definition -/

/-- "Some hits replaced": `b` is obtained from `s` by replacing zero or more container applications
matching entries `a : Fin reg.length` with `.priv a` applied to `P` and recursively related
trailing arguments `rest_b`. Allowing `Forall₂ PartialRepl` on `rest_s`/`rest_b` keeps the relation
closed under `substOne` and `ExposeStepCanon` after β-reduction. -/
inductive PartialRepl (P : List OpenBinderT) (lsB : List ULevel) (reg : Registry) :
    OpenTerm → OpenTerm → Prop where
  | hit {a : Fin reg.length} {rest_s rest_b : List OpenTerm} :
      List.Forall₂ (PartialRepl P lsB reg) rest_s rest_b →
      PartialRepl P lsB reg
        ((OpenTermH.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
          (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))
        ((OpenTermH.const (.priv a.val) lsB).apps (OpenTermH.vars P ++ rest_b))
  | bound {i} : PartialRepl P lsB reg (.bound i) (.bound i)
  | free {x} : PartialRepl P lsB reg (.free x) (.free x)
  | sort {l} : PartialRepl P lsB reg (.sort l) (.sort l)
  | const {hd us} : PartialRepl P lsB reg (.const hd us) (.const hd us)
  | natLit {k} : PartialRepl P lsB reg (.natLit k) (.natLit k)
  | strLit {s} : PartialRepl P lsB reg (.strLit s) (.strLit s)
  | app {f f' a a'} : PartialRepl P lsB reg f f' → PartialRepl P lsB reg a a' →
      PartialRepl P lsB reg (.app f a) (.app f' a')
  | lam {t t' b b'} : PartialRepl P lsB reg t t' → PartialRepl P lsB reg b b' →
      PartialRepl P lsB reg (.lam t b) (.lam t' b')
  | pi {t t' b b'} : PartialRepl P lsB reg t t' → PartialRepl P lsB reg b b' →
      PartialRepl P lsB reg (.pi t b) (.pi t' b')
  | letE {t t' v v' b b'} : PartialRepl P lsB reg t t' → PartialRepl P lsB reg v v' →
      PartialRepl P lsB reg b b' → PartialRepl P lsB reg (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : PartialRepl P lsB reg s s' →
      PartialRepl P lsB reg (.proj o i s) (.proj o i s')

/-! ### 2. Structural, simulation, and collapse lemmas -/

section Structural

variable {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}

theorem PartialRepl.refl : ∀ e : OpenTerm, PartialRepl P lsB reg e e
  | .bound _ => .bound
  | .free _ => .free
  | .sort _ => .sort
  | .const _ _ => .const
  | .natLit _ => .natLit
  | .strLit _ => .strLit
  | .app f a => .app (PartialRepl.refl f) (PartialRepl.refl a)
  | .lam t b => .lam (PartialRepl.refl t) (PartialRepl.refl b)
  | .pi t b => .pi (PartialRepl.refl t) (PartialRepl.refl b)
  | .letE t v b => .letE (PartialRepl.refl t) (PartialRepl.refl v) (PartialRepl.refl b)
  | .proj _ _ s => .proj (PartialRepl.refl s)

theorem PartialRepl.apps {f f' : OpenTerm} {xs ys : List OpenTerm}
    (hf : PartialRepl P lsB reg f f') (hxs : List.Forall₂ (PartialRepl P lsB reg) xs ys) :
    PartialRepl P lsB reg (f.apps xs) (f'.apps ys) := by
  induction hxs generalizing f f' with
  | nil => exact hf
  | cons hx _ ih => exact ih (.app hf hx)

private theorem openTermH_mapVars_id_closed {Hd : Type}
    {onB : Nat → Nat → OpenTermH Hd}
    (hb : ∀ d i, i < d → onB d i = .bound i) :
    ∀ {t : OpenTermH Hd} (d : Nat), t.ClosedAt d →
      t.mapVars onB (fun _ x => .free x) d = t
  | .bound i, d, h => hb d i h
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app _ _, d, ⟨hf, ha⟩ =>
      congrArg₂ OpenTermH.app (openTermH_mapVars_id_closed hb d hf) (openTermH_mapVars_id_closed hb d ha)
  | .lam _ _, d, ⟨ht, hb'⟩ =>
      congrArg₂ OpenTermH.lam (openTermH_mapVars_id_closed hb d ht) (openTermH_mapVars_id_closed hb (d + 1) hb')
  | .pi _ _, d, ⟨ht, hb'⟩ =>
      congrArg₂ OpenTermH.pi (openTermH_mapVars_id_closed hb d ht) (openTermH_mapVars_id_closed hb (d + 1) hb')
  | .letE _ _ _, d, ⟨ht, hv, hb'⟩ => by
      have h1 := openTermH_mapVars_id_closed hb d ht
      have h2 := openTermH_mapVars_id_closed hb d hv
      have h3 := openTermH_mapVars_id_closed hb (d + 1) hb'
      simp only [OpenTermH.mapVars, h1, h2, h3]
  | .proj _ _ _, d, hs => congrArg (OpenTermH.proj _ _) (openTermH_mapVars_id_closed hb d hs)

private theorem openTermH_mapVars_id_scoped {xs : List Nat}
    {onF : Nat → Nat → OpenTerm}
    (hf : ∀ d x, x ∈ xs → onF d x = .free x) :
    ∀ {t : OpenTerm} (d : Nat), t.ClosedAt d → ScopedT xs t →
      t.mapVars (fun _ i => .bound i) onF d = t
  | .bound _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .natLit _, _, _, _ | .strLit _, _, _, _ => rfl
  | .free x, d, _, hx => hf d x hx
  | .app _ _, d, ⟨cf, ca⟩, ⟨sf, sa⟩ =>
      congrArg₂ OpenTermH.app (openTermH_mapVars_id_scoped hf d cf sf)
        (openTermH_mapVars_id_scoped hf d ca sa)
  | .lam _ _, d, ⟨ct, cb⟩, ⟨st, sb⟩ =>
      congrArg₂ OpenTermH.lam (openTermH_mapVars_id_scoped hf d ct st)
        (openTermH_mapVars_id_scoped hf (d + 1) cb sb)
  | .pi _ _, d, ⟨ct, cb⟩, ⟨st, sb⟩ =>
      congrArg₂ OpenTermH.pi (openTermH_mapVars_id_scoped hf d ct st)
        (openTermH_mapVars_id_scoped hf (d + 1) cb sb)
  | .letE _ _ _, d, ⟨ct, cv, cb⟩, ⟨st, sv, sb⟩ => by
      have h1 := openTermH_mapVars_id_scoped hf d ct st
      have h2 := openTermH_mapVars_id_scoped hf d cv sv
      have h3 := openTermH_mapVars_id_scoped hf (d + 1) cb sb
      simp only [OpenTermH.mapVars, h1, h2, h3]
  | .proj _ _ _, d, cs, ss => congrArg (OpenTermH.proj _ _) (openTermH_mapVars_id_scoped hf d cs ss)

private theorem openTerm_substOne_apps (v : OpenTerm) (d : Nat) (f : OpenTerm) (xs : List OpenTerm) :
    (f.apps xs).substOne v d = (f.substOne v d).apps (xs.map (OpenTermH.substOne · v d)) :=
  OpenTermH.mapVars_apps _ _ d f xs

private theorem openTerm_substOne_of_closedAt {t : OpenTerm} (hcl : t.ClosedAt 0)
    (v : OpenTerm) (d : Nat) : t.substOne v d = t :=
  openTermH_mapVars_id_closed (fun d' i hi => by simp [hi]) d
    (openTerm_closedAt_mono (Nat.zero_le d) hcl)

private theorem openTerm_vars_substOne (v : OpenTerm) (d : Nat) :
    (OpenTermH.vars P).map (OpenTermH.substOne · v d) = OpenTermH.vars P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [OpenTermH.vars, List.map_cons, List.map_cons]
    exact congrArg (List.cons _) ih

private theorem sizeOf_le_apps (f : OpenTerm) (xs : List OpenTerm) :
    sizeOf f ≤ sizeOf (f.apps xs) := by
  induction xs generalizing f with
  | nil => exact le_refl _
  | cons x xs ih =>
    have h1 := ih (.app f x)
    have h2 : sizeOf f < sizeOf (OpenTermH.app f x) := by simp only [OpenTermH.app.sizeOf_spec]; omega
    change sizeOf f ≤ sizeOf ((OpenTermH.app f x).apps xs)
    omega

private theorem sizeOf_lt_apps (f : OpenTerm) {xs : List OpenTerm}
    {x : OpenTerm} (hx : x ∈ xs) : sizeOf x < sizeOf (f.apps xs) := by
  induction xs generalizing f with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · have h1 := sizeOf_le_apps (.app f x) ys
      have h2 : sizeOf x < sizeOf (OpenTermH.app f x) := by simp only [OpenTermH.app.sizeOf_spec]; omega
      change sizeOf x < sizeOf ((OpenTermH.app f x).apps ys)
      omega
    · exact ih (.app f y) hy

private theorem partialRepl_shift_aux
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {s b : OpenTerm} (h : PartialRepl P lsB reg s b) (d n : Nat) :
    PartialRepl P lsB reg
      (s.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d)
      (b.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d) := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b hrest =>
    rw [OpenTermH.mapVars_apps, OpenTermH.mapVars_apps, List.map_append, List.map_append]
    have hps : ((reg[a].key.abstractedParams.map (dexprOpenAt P)).map
        (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d)) =
        reg[a].key.abstractedParams.map (dexprOpenAt P) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact openTermH_mapVars_id_closed (fun d' i hi => by simp [hi]) d
        (openTerm_closedAt_mono (Nat.zero_le d) (hregClosed a p hp).1)
    have hvars : (OpenTermH.vars P).map
        (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d) =
        OpenTermH.vars P := by
      have hgo : ∀ Q : List OpenBinderT, (OpenTermH.vars Q).map
          (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d) =
          OpenTermH.vars Q := fun Q => by
        induction Q with
        | nil => rfl
        | cons p ps ih => rw [OpenTermH.vars, List.map_cons, List.map_cons]; exact congrArg (List.cons _) ih
      exact hgo P
    rw [hps, hvars]
    have hrest' : ∀ {rs rb : List OpenTerm}, List.Forall₂ (PartialRepl P lsB reg) rs rb →
        (∀ x ∈ rs, sizeOf x < sizeOf ((OpenTermH.const (.name reg[a].key.containerOcc)
          (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
          (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))) →
        List.Forall₂ (PartialRepl P lsB reg)
          (rs.map (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d))
          (rb.map (OpenTermH.mapVars (fun d' i => .bound (if i < d' then i else i + n)) (fun _ x => .free x) d)) := by
      intro rs rb hfa
      induction hfa with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (partialRepl_shift_aux hregClosed hr d n)
          (ih fun x hx => hsz x (List.mem_cons_of_mem _ hx))
    exact .hit (hrest' hrest fun x hx => sizeOf_lt_apps _ (List.mem_append_right _ hx))
  | .bound | .free | .sort | .const | .natLit | .strLit => exact PartialRepl.refl _
  | .app hf ha =>
    exact .app (partialRepl_shift_aux hregClosed hf d n) (partialRepl_shift_aux hregClosed ha d n)
  | .lam ht hb =>
    exact .lam (partialRepl_shift_aux hregClosed ht d n) (partialRepl_shift_aux hregClosed hb (d + 1) n)
  | .pi ht hb =>
    exact .pi (partialRepl_shift_aux hregClosed ht d n) (partialRepl_shift_aux hregClosed hb (d + 1) n)
  | .letE ht hv hb =>
    exact .letE (partialRepl_shift_aux hregClosed ht d n) (partialRepl_shift_aux hregClosed hv d n)
      (partialRepl_shift_aux hregClosed hb (d + 1) n)
  | .proj hs => exact .proj (partialRepl_shift_aux hregClosed hs d n)
termination_by sizeOf s

theorem PartialRepl.shift
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {s b : OpenTerm} (h : PartialRepl P lsB reg s b) (n : Nat) :
    PartialRepl P lsB reg (s.shift n) (b.shift n) :=
  partialRepl_shift_aux hregClosed h 0 n

theorem PartialRepl.substOne
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {s b v v' : OpenTerm}
    (hs : PartialRepl P lsB reg s b) (hv : PartialRepl P lsB reg v v') (d : Nat) :
    PartialRepl P lsB reg (s.substOne v d) (b.substOne v' d) := by
  match hs with
  | @PartialRepl.hit _ _ _ a rest_s rest_b hrest =>
    rw [openTerm_substOne_apps, openTerm_substOne_apps, List.map_append, List.map_append]
    have hps : ((reg[a].key.abstractedParams.map (dexprOpenAt P)).map (OpenTermH.substOne · v d)) =
        reg[a].key.abstractedParams.map (dexprOpenAt P) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact openTerm_substOne_of_closedAt (hregClosed a p hp).1 v d
    rw [hps, openTerm_vars_substOne]
    have hrest' : ∀ {rs rb : List OpenTerm}, List.Forall₂ (PartialRepl P lsB reg) rs rb →
        (∀ x ∈ rs, sizeOf x < sizeOf ((OpenTermH.const (.name reg[a].key.containerOcc)
          (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
          (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))) →
        List.Forall₂ (PartialRepl P lsB reg)
          (rs.map (OpenTermH.substOne · v d)) (rb.map (OpenTermH.substOne · v' d)) := by
      intro rs rb hfa
      induction hfa with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (PartialRepl.substOne hregClosed hr hv d)
          (ih fun x hx => hsz x (List.mem_cons_of_mem _ hx))
    exact .hit (hrest' hrest fun x hx => sizeOf_lt_apps _ (List.mem_append_right _ hx))
  | .bound =>
    dsimp only [OpenTermH.substOne, OpenTermH.mapVars]
    split
    · exact .bound
    · split
      · exact PartialRepl.shift hregClosed hv d
      · exact .bound
  | .free | .sort | .const | .natLit | .strLit => exact PartialRepl.refl _
  | .app hf ha =>
      exact .app (PartialRepl.substOne hregClosed hf hv d) (PartialRepl.substOne hregClosed ha hv d)
  | .lam ht hb =>
      exact .lam (PartialRepl.substOne hregClosed ht hv d) (PartialRepl.substOne hregClosed hb hv (d + 1))
  | .pi ht hb =>
      exact .pi (PartialRepl.substOne hregClosed ht hv d) (PartialRepl.substOne hregClosed hb hv (d + 1))
  | .letE ht hv0 hb =>
      exact .letE (PartialRepl.substOne hregClosed ht hv d)
        (PartialRepl.substOne hregClosed hv0 hv d)
        (PartialRepl.substOne hregClosed hb hv (d + 1))
  | .proj hs0 => exact .proj (PartialRepl.substOne hregClosed hs0 hv d)
termination_by sizeOf s

private theorem partialRepl_abstractOne_aux
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {s b : OpenTerm}
    (hs : PartialRepl P lsB reg s b) {x : Nat} (hx : x ∉ P.map Prod.fst) (d : Nat) :
    PartialRepl P lsB reg
      (s.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d)
      (b.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d) := by
  match hs with
  | @PartialRepl.hit _ _ _ a rest_s rest_b hrest =>
    rw [OpenTermH.mapVars_apps, OpenTermH.mapVars_apps, List.map_append, List.map_append]
    have hps : ((reg[a].key.abstractedParams.map (dexprOpenAt P)).map
        (OpenTermH.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d)) =
        reg[a].key.abstractedParams.map (dexprOpenAt P) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact openTermH_mapVars_id_scoped (fun _ y hy => by
        have hne : y ≠ x := fun h => hx (h ▸ hy)
        simp [hne]) d (openTerm_closedAt_mono (Nat.zero_le d) (hregClosed a p hp).1) (hregClosed a p hp).2
    have hvars : (OpenTermH.vars P).map
        (OpenTermH.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d) =
        OpenTermH.vars P := by
      have hgo : ∀ Q : List OpenBinderT, x ∉ Q.map Prod.fst → (OpenTermH.vars Q).map
          (OpenTermH.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d) =
          OpenTermH.vars Q := fun Q => by
        induction Q with
        | nil => intro _; rfl
        | cons p ps ih =>
          intro hq
          simp only [List.map_cons, List.mem_cons, not_or] at hq
          have hne : p.1 ≠ x := fun h => hq.1 h.symm
          rw [OpenTermH.vars, List.map_cons, List.map_cons]
          congr 1
          · simp only [OpenTermH.mapVars, hne, ↓reduceIte]
          · exact ih hq.2
      exact hgo P hx
    rw [hps, hvars]
    have hrest' : ∀ {rs rb : List OpenTerm}, List.Forall₂ (PartialRepl P lsB reg) rs rb →
        (∀ y ∈ rs, sizeOf y < sizeOf ((OpenTermH.const (.name reg[a].key.containerOcc)
          (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
          (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))) →
        List.Forall₂ (PartialRepl P lsB reg)
          (rs.map (OpenTermH.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d))
          (rb.map (OpenTermH.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d)) := by
      intro rs rb hfa
      induction hfa with
      | nil => intro _; exact .nil
      | cons hr _ ih =>
        intro hsz
        have hlt := hsz _ (List.mem_cons_self ..)
        exact .cons (partialRepl_abstractOne_aux hregClosed hr hx d)
          (ih fun y hy => hsz y (List.mem_cons_of_mem _ hy))
    exact .hit (hrest' hrest fun y hy => sizeOf_lt_apps _ (List.mem_append_right _ hy))
  | .bound | .free | .sort | .const | .natLit | .strLit => exact PartialRepl.refl _
  | .app hf ha =>
      exact .app (partialRepl_abstractOne_aux hregClosed hf hx d) (partialRepl_abstractOne_aux hregClosed ha hx d)
  | .lam ht hb =>
      exact .lam (partialRepl_abstractOne_aux hregClosed ht hx d) (partialRepl_abstractOne_aux hregClosed hb hx (d + 1))
  | .pi ht hb =>
      exact .pi (partialRepl_abstractOne_aux hregClosed ht hx d) (partialRepl_abstractOne_aux hregClosed hb hx (d + 1))
  | .letE ht hv hb =>
      exact .letE (partialRepl_abstractOne_aux hregClosed ht hx d)
        (partialRepl_abstractOne_aux hregClosed hv hx d) (partialRepl_abstractOne_aux hregClosed hb hx (d + 1))
  | .proj hs0 => exact .proj (partialRepl_abstractOne_aux hregClosed hs0 hx d)
termination_by sizeOf s

theorem PartialRepl.abstractOne
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {s b : OpenTerm}
    (hs : PartialRepl P lsB reg s b) {x : Nat} (hx : x ∉ P.map Prod.fst) :
    PartialRepl P lsB reg (s.abstractOne x) (b.abstractOne x) :=
  partialRepl_abstractOne_aux hregClosed hs hx 0

/-! #### Entry from `ReplaceBodyAt` (6) -/

private theorem openAtDepth_abstractParam_aux {np cb : Nat} {xs : List Nat} (hxs : xs.length = np) :
    ∀ (d : DExpr SessionHead) (inner : Nat) {d' : DExpr SessionHead},
      DExpr.abstractParam np cb inner d = some d' →
      (dexprToOpen d).mapVars
        (fun depth i =>
          if h : cb + depth ≤ i ∧ i - (cb + depth) < xs.length then
            .free (xs[xs.length - 1 - (i - (cb + depth))]'(by omega))
          else .bound i) (fun _ x => .free x) inner =
      (dexprToOpen d').mapVars
        (fun depth i =>
          if h : depth ≤ i ∧ i - depth < xs.length then
            .free (xs[xs.length - 1 - (i - depth)]'(by omega))
          else .bound i) (fun _ x => .free x) inner
  | .bound idx, inner, d', h => by
    simp only [DExpr.abstractParam] at h
    by_cases h1 : idx < inner
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      have hn1 : ¬ (cb + inner ≤ idx ∧ idx - (cb + inner) < xs.length) := by omega
      have hn2 : ¬ (inner ≤ idx ∧ idx - inner < xs.length) := by omega
      simp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, hn1, hn2]
    · by_cases h2 : idx < inner + cb
      · simp [h1, h2] at h
      · by_cases h3 : idx < inner + cb + np
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h; subst h
          have hy1 : cb + inner ≤ idx ∧ idx - (cb + inner) < xs.length := by omega
          have hy2 : inner ≤ idx - cb ∧ idx - cb - inner < xs.length := by omega
          have heqIdx : xs.length - 1 - (idx - (cb + inner)) = xs.length - 1 - (idx - cb - inner) := by omega
          simp only [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, dite_eq_left hy1, dite_eq_left hy2, heqIdx]
        · simp [h1, h2, h3] at h
  | .sort _, _, _, h => by cases h; rfl
  | .const _ _, _, _, h => by cases h; rfl
  | .natLit _, _, _, h => by cases h; rfl
  | .strLit _, _, _, h => by cases h; rfl
  | .app f a, inner, d', h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf, a', ha, rfl⟩ := h
    exact congrArg₂ OpenTermH.app
      (openAtDepth_abstractParam_aux hxs f inner hf)
      (openAtDepth_abstractParam_aux hxs a inner ha)
  | .lam t b, inner, d', h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, b', hb, rfl⟩ := h
    exact congrArg₂ OpenTermH.lam
      (openAtDepth_abstractParam_aux hxs t inner ht)
      (openAtDepth_abstractParam_aux hxs b (inner + 1) hb)
  | .pi t b, inner, d', h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, b', hb, rfl⟩ := h
    exact congrArg₂ OpenTermH.pi
      (openAtDepth_abstractParam_aux hxs t inner ht)
      (openAtDepth_abstractParam_aux hxs b (inner + 1) hb)
  | .letE t v b, inner, d', h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, v', hv, b', hb, rfl⟩ := h
    have h1 := openAtDepth_abstractParam_aux hxs t inner ht
    have h2 := openAtDepth_abstractParam_aux hxs v inner hv
    have h3 := openAtDepth_abstractParam_aux hxs b (inner + 1) hb
    simp only [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, h1, h2, h3]
  | .proj o i s, inner, d', h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs, rfl⟩ := h
    exact congrArg (OpenTermH.proj o i) (openAtDepth_abstractParam_aux hxs s inner hs)

theorem openAtDepth_abstractParam {np cb : Nat} {xs : List Nat} (hxs : xs.length = np)
    {d d' : DExpr SessionHead} (h : DExpr.abstractParam np cb 0 d = some d') :
    openAtDepth cb xs (dexprToOpen d) = openAtDepth 0 xs (dexprToOpen d') := by
  have h0 := openAtDepth_abstractParam_aux hxs d 0 h
  simpa [openAtDepth] using h0

private theorem dexprToOpen_foldl_app (f : DExpr SessionHead) (xs : List (DExpr SessionHead)) :
    dexprToOpen (xs.foldl DExpr.app f) = (dexprToOpen f).apps (xs.map dexprToOpen) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem openAtDepth_apps (cb : Nat) (xs : List Nat) (f : OpenTerm) (args : List OpenTerm) :
    openAtDepth cb xs (f.apps args) = (openAtDepth cb xs f).apps (args.map (openAtDepth cb xs)) :=
  OpenTermH.mapVars_apps _ _ 0 f args

private theorem openAtDepth_ofFn_paramBounds {cb : Nat} {P : List OpenBinderT} :
    (List.ofFn (fun j : Fin P.length => DExpr.bound (cb + (P.length - 1 - j.val)))).map
      (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d)) = OpenTermH.vars P := by
  apply List.ext_getElem
  · simp [OpenTermH.vars]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, OpenTermH.vars]
    have hlt : i < P.length := by simpa [OpenTermH.vars] using h2
    have hin : cb + 0 ≤ cb + (P.length - 1 - i) ∧ cb + (P.length - 1 - i) - (cb + 0) < (P.map Prod.fst).length := by
      simp; omega
    have heqIdx : (P.map Prod.fst).length - 1 - (cb + (P.length - 1 - i) - (cb + 0)) = i := by
      simp only [List.length_map]; omega
    simp only [dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars, dite_eq_left hin, heqIdx,
      List.getElem_map]

private theorem openAtDepth_privApp {np cb a : Nat} {P : List OpenBinderT} {lsB : List ULevel}
    (hnp : P.length = np) (tail : List (DExpr SessionHead)) :
    openAtDepth cb (P.map Prod.fst)
      (dexprToOpen (privApp SessionHead.priv np (lsB.map ULevel.toRaw) cb a tail)) =
    (OpenTermH.const (.priv a) lsB).apps (OpenTermH.vars P ++ tail.map (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d))) := by
  subst hnp
  unfold privApp
  rw [dexprToOpen_foldl_app, openAtDepth_apps, List.map_map, List.map_append]
  have hls : (lsB.map ULevel.toRaw).map ULevel.ofRaw = lsB := by
    rw [List.map_map]
    exact List.map_id'' (fun u => ULevel.ofRaw_toRaw u) lsB
  have hhd : openAtDepth cb (P.map Prod.fst) (dexprToOpen (.const (.priv a) (lsB.map ULevel.toRaw))) =
      .const (.priv a) lsB := by
    simp only [dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars, hls]
  rw [hhd]
  simp only [Function.comp_def]
  rw [openAtDepth_ofFn_paramBounds]

private theorem openAtDepth_lam_dexpr (cb : Nat) (xs : List Nat) (t b : DExpr SessionHead) :
    openAtDepth cb xs (dexprToOpen (.lam t b)) =
      .lam (openAtDepth cb xs (dexprToOpen t)) (openAtDepth (cb + 1) xs (dexprToOpen b)) := by
  change openAtDepth cb xs (.lam (dexprToOpen t) (dexprToOpen b)) = _
  unfold openAtDepth
  simp only [OpenTermH.mapVars]
  congr 1
  clear t
  suffices h : ∀ (u : OpenTerm) (d : Nat),
      u.mapVars (fun d' i => if h : cb + d' ≤ i ∧ i - (cb + d') < xs.length then
          .free (xs[xs.length - 1 - (i - (cb + d'))]'(by omega)) else .bound i)
        (fun _ x => .free x) (d + 1) =
      u.mapVars (fun d' i => if h : cb + 1 + d' ≤ i ∧ i - (cb + 1 + d') < xs.length then
          .free (xs[xs.length - 1 - (i - (cb + 1 + d'))]'(by omega)) else .bound i)
        (fun _ x => .free x) d from h (dexprToOpen b) 0
  intro u
  induction u with
  | bound i =>
    intro d
    simp only [OpenTermH.mapVars, show cb + (d + 1) = cb + 1 + d by omega]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | app _ _ ih1 ih2 => intro d; exact congrArg₂ OpenTermH.app (ih1 d) (ih2 d)
  | lam _ _ ih1 ih2 => intro d; exact congrArg₂ OpenTermH.lam (ih1 d) (ih2 (d + 1))
  | pi _ _ ih1 ih2 => intro d; exact congrArg₂ OpenTermH.pi (ih1 d) (ih2 (d + 1))
  | letE _ _ _ ih1 ih2 ih3 =>
    intro d; simp only [OpenTermH.mapVars, ih1 d, ih2 d, ih3 (d + 1)]
  | proj o i _ ih => intro d; exact congrArg (OpenTermH.proj o i) (ih d)

private theorem openAtDepth_pi_dexpr (cb : Nat) (xs : List Nat) (t b : DExpr SessionHead) :
    openAtDepth cb xs (dexprToOpen (.pi t b)) =
      .pi (openAtDepth cb xs (dexprToOpen t)) (openAtDepth (cb + 1) xs (dexprToOpen b)) := by
  have h := openAtDepth_lam_dexpr cb xs t b
  simp only [dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars] at h ⊢
  injection h with _ hb
  exact congrArg₂ OpenTermH.pi rfl hb

private theorem openAtDepth_letE_dexpr (cb : Nat) (xs : List Nat) (t v b : DExpr SessionHead) :
    openAtDepth cb xs (dexprToOpen (.letE t v b)) =
      .letE (openAtDepth cb xs (dexprToOpen t)) (openAtDepth cb xs (dexprToOpen v))
        (openAtDepth (cb + 1) xs (dexprToOpen b)) := by
  have h := openAtDepth_lam_dexpr cb xs t b
  simp only [dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars] at h ⊢
  injection h with _ hb
  rw [hb]

private theorem replaceBodyAt_reg_prefix
    {containers : SessionHead → Option (ContainerAt SessionHead Name)}
    {primary : List SessionHead} {np cb : Nat} {lsB : List ULevel}
    {e out : DExpr SessionHead} {σ τ : RunState SessionHead Name}
    (hrb : ReplaceBodyAt containers primary SessionHead.priv sessionLitSupport np
      (lsB.map ULevel.toRaw) cb e σ out τ) : σ.1 <+: τ.1 := by
  induction hrb with
  | existing _ _ _ _ => exact List.prefix_rfl
  | leaf _ => exact List.prefix_rfl
  | allocate _ _ _ _ _ => exact List.prefix_append _ _
  | app _ _ _ ih1 ih2 => exact ih1.trans ih2
  | pi _ _ ih1 ih2 => exact ih1.trans ih2
  | lam _ _ ih1 ih2 => exact ih1.trans ih2
  | letE _ _ _ ih1 ih2 ih3 => exact (ih1.trans ih2).trans ih3
  | proj _ ih => exact ih

private theorem openAtDepth_mapM_abstractParam {np cb : Nat} {P : List OpenBinderT} (hnp : P.length = np)
    {xs ys : List (DExpr SessionHead)}
    (habs : xs.mapM (DExpr.abstractParam np cb 0) = some ys) :
    xs.map (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d)) = ys.map (dexprOpenAt P) := by
  have hfa := List.mapM_eq_some_iff_forall₂.mp habs
  clear habs
  induction hfa with
  | nil => rfl
  | cons h1 _ ih =>
    rw [List.map_cons, List.map_cons, ih, dexprOpenAt, openAtDepth_abstractParam (by simp [hnp]) h1]

theorem PartialRepl.of_replaceBodyAt
    {containers primary} {np cb : Nat} {e out σ τ}
    (hnp : P.length = np)
    (hcat : ∀ hd ci, containers hd = some ci →
      hd = .name ci.occ ∧ ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (hrb : ReplaceBodyAt containers primary SessionHead.priv sessionLitSupport np
      (lsB.map ULevel.toRaw) cb e σ out τ)
    (hσ : σ.1 <+: reg) (hτ : τ.1 <+: reg) :
    PartialRepl P lsB reg
      (openAtDepth cb (P.map Prod.fst) (dexprToOpen e))
      (openAtDepth cb (P.map Prod.fst) (dexprToOpen out)) := by
  induction hrb with
  | @existing cb e hd ls args ci absDs σ hhit habs a hkey =>
    obtain ⟨hsp, hcont, _, hlenArgs, _⟩ := hhit
    obtain ⟨rfl, _⟩ := hcat hd ci hcont
    have heFold : e = args.foldl DExpr.app (.const (.name ci.occ) ls) := by
      have h1 := dexpr_spine_eq_foldl e; rw [hsp] at h1; exact h1.symm
    have haLt : a.val < reg.length := Nat.lt_of_lt_of_le a.isLt hσ.length_le
    have haKey : reg[a.val].key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩ := by
      rw [← hσ.getElem a.isLt]; exact hkey
    have htake := openAtDepth_mapM_abstractParam hnp habs
    rw [heFold, dexprToOpen_foldl_app, openAtDepth_apps, List.map_map]
    simp only [Function.comp_def]
    conv_lhs => rw [← List.take_append_drop ci.nparams args, List.map_append, htake]
    rw [openAtDepth_privApp hnp]
    have hhit' := PartialRepl.hit (P := P) (lsB := lsB) (reg := reg) (a := ⟨a.val, haLt⟩)
      (rest_s := (args.drop ci.nparams).map (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d)))
      (rest_b := (args.drop ci.nparams).map (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d)))
      (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => PartialRepl.refl _⟩)
    simpa only [Fin.getElem_fin, haKey, dexprToOpen, OpenTerm.ofDExpr,
      openAtDepth, OpenTermH.mapVars] using hhit'
  | @allocate cb e hd ls args ci absDs σ entries hhit habs _ hsibs hsortLt =>
    obtain ⟨hsp, hcont, _, hlenArgs, _⟩ := hhit
    obtain ⟨rfl, hsibOcc⟩ := hcat hd ci hcont
    obtain ⟨hso, _, hne, hentries⟩ := hsibs
    have heFold : e = args.foldl DExpr.app (.const (.name ci.occ) ls) := by
      have h1 := dexpr_spine_eq_foldl e; rw [hsp] at h1; exact h1.symm
    have haIdxLt : σ.1.length + ci.sortIdx < (σ.1 ++ entries).length := by
      simp only [List.length_append]; omega
    have haLt : σ.1.length + ci.sortIdx < reg.length := Nat.lt_of_lt_of_le haIdxLt hτ.length_le
    have haKey : reg[σ.1.length + ci.sortIdx].key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩ := by
      rw [← hτ.getElem haIdxLt, List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      have hsort : ci.sortIdx < ci.nsorts := by omega
      have h1 := (hentries ⟨ci.sortIdx, hsort⟩).1
      rw [List.getElem?_eq_getElem (by omega)] at hsibOcc
      injection hsibOcc with hsibEq
      simpa only [hsibEq] using h1
    have htake := openAtDepth_mapM_abstractParam hnp habs
    rw [heFold, dexprToOpen_foldl_app, openAtDepth_apps, List.map_map]
    simp only [Function.comp_def]
    conv_lhs => rw [← List.take_append_drop ci.nparams args, List.map_append, htake]
    rw [openAtDepth_privApp hnp]
    have hhit' := PartialRepl.hit (P := P) (lsB := lsB) (reg := reg)
      (a := ⟨σ.1.length + ci.sortIdx, haLt⟩)
      (rest_s := (args.drop ci.nparams).map (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d)))
      (rest_b := (args.drop ci.nparams).map (fun d => openAtDepth cb (P.map Prod.fst) (dexprToOpen d)))
      (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => PartialRepl.refl _⟩)
    simpa only [Fin.getElem_fin, haKey, dexprToOpen, OpenTerm.ofDExpr,
      openAtDepth, OpenTermH.mapVars] using hhit'
  | @app cb f a f' a' σ τ υ _ hrf hra ihf iha =>
    have hτυ : τ.1 <+: υ.1 := replaceBodyAt_reg_prefix hra
    exact .app (ihf hσ (hτυ.trans hτ)) (iha (hτυ.trans hτ) hτ)
  | @pi cb A B A' B' σ τ υ hrA hrB ihA ihB =>
    have hτυ : τ.1 <+: υ.1 := replaceBodyAt_reg_prefix hrB
    rw [openAtDepth_pi_dexpr, openAtDepth_pi_dexpr]
    exact .pi (ihA hσ (hτυ.trans hτ)) (ihB (hτυ.trans hτ) hτ)
  | @lam cb A B A' B' σ τ υ hrA hrB ihA ihB =>
    have hτυ : τ.1 <+: υ.1 := replaceBodyAt_reg_prefix hrB
    rw [openAtDepth_lam_dexpr, openAtDepth_lam_dexpr]
    exact .lam (ihA hσ (hτυ.trans hτ)) (ihB (hτυ.trans hτ) hτ)
  | @letE cb A v B A' v' B' σ τ υ ω hrA hrv hrB ihA ihv ihB =>
    have hυω : υ.1 <+: ω.1 := replaceBodyAt_reg_prefix hrB
    have hτυ : τ.1 <+: υ.1 := replaceBodyAt_reg_prefix hrv
    rw [openAtDepth_letE_dexpr, openAtDepth_letE_dexpr]
    exact .letE (ihA hσ ((hτυ.trans hυω).trans hτ)) (ihv (hτυ.trans (hυω.trans hτ)) (hυω.trans hτ))
      (ihB (hυω.trans hτ) hτ)
  | proj _ ih => exact .proj (ih hσ hτ)
  | leaf _ => exact PartialRepl.refl _

/-! #### Spine decomposition helpers for (7) & (8) -/

private theorem openTermH_spine_apps_nonApp {Hd : Type} {f : OpenTermH Hd}
    (h : ∀ g a, f ≠ .app g a) (xs : List (OpenTermH Hd)) :
    (f.apps xs).spine = (f, xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    cases f with
    | app g a => exact absurd rfl (h g a)
    | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _
    | natLit _ | strLit _ => rfl
  | append_singleton xs x ih =>
    unfold OpenTermH.apps
    rw [List.foldl_append]
    change ((f.apps xs).app x).spine = (f, xs ++ [x])
    simp only [OpenTermH.spine, ih]

private theorem list_forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem partialRepl_spine_lam_left {s b A body : OpenTerm} {args : List OpenTerm}
    (h : PartialRepl P lsB reg s b) (hsp : s.spine = (.lam A body, args)) :
    ∃ A' body' args', b.spine = (.lam A' body', args') ∧
      PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg body body' ∧
      List.Forall₂ (PartialRepl P lsB reg) args args' := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b _ =>
    rw [openTermH_spine_apps_nonApp (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _; cases hhd
  | @PartialRepl.app _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨A', body', args₂, hspB, hA, hbody, hfa⟩ := partialRepl_spine_lam_left hf hspF
      refine ⟨A', body', args₂ ++ [a'], ?_, hA, hbody, list_forall₂_append hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspB]
  | .lam ht hb =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hA hB; subst hA; subst hB; subst hargs
    exact ⟨_, _, [], rfl, ht, hb, .nil⟩
  | .bound | .free | .sort | .const | .natLit | .strLit | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; injection hsp with hhd _; cases hhd
termination_by sizeOf s

private theorem partialRepl_spine_lam_right {s b A' body' : OpenTerm} {args' : List OpenTerm}
    (h : PartialRepl P lsB reg s b) (hsp : b.spine = (.lam A' body', args')) :
    ∃ A body args, s.spine = (.lam A body, args) ∧
      PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg body body' ∧
      List.Forall₂ (PartialRepl P lsB reg) args args' := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b _ =>
    rw [openTermH_spine_apps_nonApp (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _; cases hhd
  | @PartialRepl.app _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f'.spine with
    | mk hd' args₂ =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨A, body, args₁, hspS, hA, hbody, hfa⟩ := partialRepl_spine_lam_right hf hspF
      refine ⟨A, body, args₁ ++ [a], ?_, hA, hbody, list_forall₂_append hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspS]
  | .lam ht hb =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hA hB; subst hA; subst hB; subst hargs
    exact ⟨_, _, [], rfl, ht, hb, .nil⟩
  | .bound | .free | .sort | .const | .natLit | .strLit | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; injection hsp with hhd _; cases hhd
termination_by sizeOf b

private theorem partialRepl_spine_letE_left {s b A v body : OpenTerm} {args : List OpenTerm}
    (h : PartialRepl P lsB reg s b) (hsp : s.spine = (.letE A v body, args)) :
    ∃ A' v' body' args', b.spine = (.letE A' v' body', args') ∧
      PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg v v' ∧ PartialRepl P lsB reg body body' ∧
      List.Forall₂ (PartialRepl P lsB reg) args args' := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b _ =>
    rw [openTermH_spine_apps_nonApp (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _; cases hhd
  | @PartialRepl.app _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨A', v', body', args₂, hspB, hA, hv, hbody, hfa⟩ := partialRepl_spine_letE_left hf hspF
      refine ⟨A', v', body', args₂ ++ [a'], ?_, hA, hv, hbody, list_forall₂_append hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspB]
  | .letE ht hv hb =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hA hV hB; subst hA; subst hV; subst hB; subst hargs
    exact ⟨_, _, _, [], rfl, ht, hv, hb, .nil⟩
  | .bound | .free | .sort | .const | .natLit | .strLit | .lam _ _ | .pi _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; injection hsp with hhd _; cases hhd
termination_by sizeOf s

private theorem partialRepl_spine_letE_right {s b A' v' body' : OpenTerm} {args' : List OpenTerm}
    (h : PartialRepl P lsB reg s b) (hsp : b.spine = (.letE A' v' body', args')) :
    ∃ A v body args, s.spine = (.letE A v body, args) ∧
      PartialRepl P lsB reg A A' ∧ PartialRepl P lsB reg v v' ∧ PartialRepl P lsB reg body body' ∧
      List.Forall₂ (PartialRepl P lsB reg) args args' := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b _ =>
    rw [openTermH_spine_apps_nonApp (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _; cases hhd
  | @PartialRepl.app _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f'.spine with
    | mk hd' args₂ =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨A, v, body, args₁, hspS, hA, hv, hbody, hfa⟩ := partialRepl_spine_letE_right hf hspF
      refine ⟨A, v, body, args₁ ++ [a], ?_, hA, hv, hbody, list_forall₂_append hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspS]
  | .letE ht hv hb =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hA hV hB; subst hA; subst hV; subst hB; subst hargs
    exact ⟨_, _, _, [], rfl, ht, hv, hb, .nil⟩
  | .bound | .free | .sort | .const | .natLit | .strLit | .lam _ _ | .pi _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; injection hsp with hhd _; cases hhd
termination_by sizeOf b

private theorem partialRepl_spine_constName_left {s b : OpenTerm} {nm : Name} {us : List ULevel}
    {args : List OpenTerm}
    (h : PartialRepl P lsB reg s b) (hsp : s.spine = (.const (.name nm) us, args))
    (hnotHit : ∀ a : Fin reg.length, reg[a].key.containerOcc ≠ nm) :
    ∃ args', b.spine = (.const (.name nm) us, args') ∧
      List.Forall₂ (PartialRepl P lsB reg) args args' := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b _ =>
    rw [openTermH_spine_apps_nonApp (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _
    injection hhd with hsh _
    injection hsh with hnm
    exact absurd hnm (hnotHit a)
  | @PartialRepl.app _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f.spine with
    | mk hd' args' =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨args₂, hspB, hfa⟩ := partialRepl_spine_constName_left hf hspF hnotHit
      refine ⟨args₂ ++ [a'], ?_, list_forall₂_append hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspB]
  | .const =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hsh hus; subst hsh; subst hus; subst hargs
    exact ⟨[], rfl, .nil⟩
  | .bound | .free | .sort | .natLit | .strLit | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; injection hsp with hhd _; cases hhd
termination_by sizeOf s

private theorem partialRepl_spine_constName_right {s b : OpenTerm} {nm : Name} {us : List ULevel}
    {args' : List OpenTerm}
    (h : PartialRepl P lsB reg s b) (hsp : b.spine = (.const (.name nm) us, args')) :
    ∃ args, s.spine = (.const (.name nm) us, args) ∧
      List.Forall₂ (PartialRepl P lsB reg) args args' := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b _ =>
    rw [openTermH_spine_apps_nonApp (fun _ _ hc => by cases hc)] at hsp
    injection hsp with hhd _
    cases hhd
  | @PartialRepl.app _ _ _ f f' a a' hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hspF : f'.spine with
    | mk hd' args₂ =>
      rw [hspF] at hsp
      injection hsp with hhd hargs
      subst hhd; subst hargs
      obtain ⟨args₁, hspS, hfa⟩ := partialRepl_spine_constName_right hf hspF
      refine ⟨args₁ ++ [a], ?_, list_forall₂_append hfa (.cons ha .nil)⟩
      simp only [OpenTermH.spine, hspS]
  | .const =>
    simp only [OpenTermH.spine] at hsp
    injection hsp with hhd hargs
    injection hhd with hsh hus; subst hsh; subst hus; subst hargs
    exact ⟨[], rfl, .nil⟩
  | .bound | .free | .sort | .natLit | .strLit | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp only [OpenTermH.spine] at hsp; injection hsp with hhd _; cases hhd
termination_by sizeOf b

private theorem row_name_ne_of_former_def {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    {r₁ r₂ : Row} (h1 : r₁ ∈ rows₀) (h2 : r₂ ∈ rows₀)
    (hf : r₁.kind.isFormer = true) {v : Term} {h : Hints} (hd : r₂.kind = .definition v h) :
    r₁.name ≠ r₂.name := by
  intro heq
  have hreq : r₁ = r₂ := by
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h2
    have hi₁' : i₁ < (rows₀.map (·.name)).length := by simp [hi₁]
    have hi₂' : i₂ < (rows₀.map (·.name)).length := by simp [hi₂]
    have hidx : i₁ = i₂ := (List.Nodup.getElem_inj_iff hnd).mp (by
      change (rows₀.map (·.name))[i₁]'hi₁' = (rows₀.map (·.name))[i₂]'hi₂'
      simp only [List.getElem_map]; exact heq)
    subst hidx; rfl
  subst hreq; rw [hd] at hf; cases hf

/-! #### Bidirectional `ExposeStepCanon` simulation (7) -/

theorem PartialRepl.step_expose_fwd {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {s b s' : OpenTerm}
    (h : PartialRepl P lsB reg s b) (hstep : ExposeStepCanon rows₀ s s') :
    ∃ b', ExposeStepCanon rows₀ b b' ∧ PartialRepl P lsB reg s' b' := by
  rcases hstep with ⟨A, body, v, rest, hsp, rfl⟩ | ⟨A, v, body, rest, hsp, rfl⟩ |
      ⟨nm, us, args, r, val, hints, hsp, hr, hname, hk, hu, hp, hlen, rfl⟩
  · obtain ⟨A', body', args', hspB, _, hbody, hfa⟩ := partialRepl_spine_lam_left h hsp
    cases hfa with
    | cons hv hrest =>
      refine ⟨(body'.substOne _ 0).apps _, Or.inl ⟨A', body', _, _, hspB, rfl⟩,
        PartialRepl.apps (PartialRepl.substOne hregClosed hbody hv 0) hrest⟩
  · obtain ⟨A', v', body', args', hspB, _, hv, hbody, hfa⟩ := partialRepl_spine_letE_left h hsp
    exact ⟨(body'.substOne v' 0).apps args', Or.inr (Or.inl ⟨A', v', body', args', hspB, rfl⟩),
      PartialRepl.apps (PartialRepl.substOne hregClosed hbody hv 0) hfa⟩
  · have hnotHit : ∀ a : Fin reg.length, reg[a].key.containerOcc ≠ nm := fun a => by
      obtain ⟨rf, hrf, hnm, hform⟩ := hregFormer a
      rw [← hnm, ← hname]; exact row_name_ne_of_former_def hnd hrf hr hform hk
    obtain ⟨args', hspB, hfa⟩ := partialRepl_spine_constName_left h hsp hnotHit
    exact ⟨(val.toOpen.substLevels r.params us).apps args',
      Or.inr (Or.inr ⟨nm, us, args', r, val, hints, hspB, hr, hname, hk, hu, hp, hlen, rfl⟩),
      PartialRepl.apps (PartialRepl.refl _) hfa⟩

theorem PartialRepl.step_expose_bwd {rows₀ : List Row}
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {s b b' : OpenTerm}
    (h : PartialRepl P lsB reg s b) (hstep : ExposeStepCanon rows₀ b b') :
    ∃ s', ExposeStepCanon rows₀ s s' ∧ PartialRepl P lsB reg s' b' := by
  rcases hstep with ⟨A', body', v', rest', hspB, rfl⟩ | ⟨A', v', body', rest', hspB, rfl⟩ |
      ⟨nm, us, args', r, val, hints, hspB, hr, hname, hk, hu, hp, hlen, rfl⟩
  · obtain ⟨A, body, args, hspS, _, hbody, hfa⟩ := partialRepl_spine_lam_right h hspB
    cases hfa with
    | cons hv hrest =>
      refine ⟨(body.substOne _ 0).apps _, Or.inl ⟨A, body, _, _, hspS, rfl⟩,
        PartialRepl.apps (PartialRepl.substOne hregClosed hbody hv 0) hrest⟩
  · obtain ⟨A, v, body, args, hspS, _, hv, hbody, hfa⟩ := partialRepl_spine_letE_right h hspB
    exact ⟨(body.substOne v 0).apps args, Or.inr (Or.inl ⟨A, v, body, args, hspS, rfl⟩),
      PartialRepl.apps (PartialRepl.substOne hregClosed hbody hv 0) hfa⟩
  · obtain ⟨args, hspS, hfa⟩ := partialRepl_spine_constName_right h hspB
    exact ⟨(val.toOpen.substLevels r.params us).apps args,
      Or.inr (Or.inr ⟨nm, us, args, r, val, hints, hspS, hr, hname, hk, hu, hp, hlen, rfl⟩),
      PartialRepl.apps (PartialRepl.refl _) hfa⟩

/-! #### Bidirectional `UnannotatesT` simulation (8) -/

private theorem partialRepl_gadgetArg_fwd {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b : OpenTerm} (h : PartialRepl P lsB reg s b) :
    (∀ s', s.gadgetArg unary binary = some s' →
      ∃ b', b.gadgetArg unary binary = some b' ∧ PartialRepl P lsB reg s' b') ∧
    (s.gadgetArg unary binary = none → b.gadgetArg unary binary = none) := by
  constructor
  · intro s' hga
    unfold OpenTerm.gadgetArg at hga ⊢
    cases hsp : s.spine with
    | mk hd args =>
      rw [hsp] at hga
      cases hd with
      | const sh ls =>
        cases sh with
        | name nm =>
          cases args with
          | nil => cases hga
          | cons a rest =>
            cases rest with
            | nil =>
              by_cases hc : unary.contains nm = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hga; subst hga
                have hmem : nm ∈ unary := List.contains_iff_mem.mp hc
                obtain ⟨rg, hrg, hnmG, _, _, _, _, _, hkd⟩ := hg.1 nm hmem
                have hnotHit : ∀ idx : Fin reg.length, reg[idx].key.containerOcc ≠ nm := fun idx => by
                  obtain ⟨rf, hrf, hnmF, hform⟩ := hregFormer idx
                  rw [← hnmF, ← hnmG]; exact row_name_ne_of_former_def hnd hrf hrg hform hkd
                obtain ⟨args', hspB, hfa⟩ := partialRepl_spine_constName_left h hsp hnotHit
                cases hfa with
                | cons ha hnil =>
                  cases hnil
                  exact ⟨_, by rw [hspB]; dsimp only; rw [ite_eq_left hc], ha⟩
              · simp only [hc] at hga; cases hga
            | cons x rest' =>
              cases rest' with
              | nil =>
                by_cases hc : binary.contains nm = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at hga; subst hga
                  have hmem : nm ∈ binary := List.contains_iff_mem.mp hc
                  obtain ⟨rg, hrg, hnmG, _, _, _, _, _, _, hkd⟩ := hg.2 nm hmem
                  have hnotHit : ∀ idx : Fin reg.length, reg[idx].key.containerOcc ≠ nm := fun idx => by
                    obtain ⟨rf, hrf, hnmF, hform⟩ := hregFormer idx
                    rw [← hnmF, ← hnmG]; exact row_name_ne_of_former_def hnd hrf hrg hform hkd
                  obtain ⟨args', hspB, hfa⟩ := partialRepl_spine_constName_left h hsp hnotHit
                  cases hfa with
                  | cons ha hfa2 =>
                    cases hfa2 with
                    | cons _ hnil =>
                      cases hnil
                      exact ⟨_, by rw [hspB]; dsimp only; rw [ite_eq_left hc], ha⟩
                · simp only [hc] at hga; cases hga
              | cons _ _ => cases hga
        | priv _ => cases hga
      | _ => cases hga
  · intro hnone
    cases hgb : b.gadgetArg unary binary with
    | none => rfl
    | some b' =>
      exfalso
      unfold OpenTerm.gadgetArg at hgb
      cases hspB : b.spine with
      | mk hd args' =>
        rw [hspB] at hgb
        cases hd with
        | const sh ls =>
          cases sh with
          | name nm =>
            obtain ⟨args, hspS, hfa⟩ := partialRepl_spine_constName_right h hspB
            cases args' with
            | nil => cases hgb
            | cons a' rest' =>
              cases rest' with
              | nil =>
                by_cases hc : unary.contains nm = true
                · cases hfa with
                  | cons _ hnil =>
                    cases hnil
                    unfold OpenTerm.gadgetArg at hnone
                    rw [hspS] at hnone; simp only [hc, ↓reduceIte] at hnone; cases hnone
                · simp only [hc] at hgb; cases hgb
              | cons x' rest'' =>
                cases rest'' with
                | nil =>
                  by_cases hc : binary.contains nm = true
                  · cases hfa with
                    | cons _ hfa2 =>
                      cases hfa2 with
                      | cons _ hnil =>
                        cases hnil
                        unfold OpenTerm.gadgetArg at hnone
                        rw [hspS] at hnone; simp only [hc, ↓reduceIte] at hnone; cases hnone
                  · simp only [hc] at hgb; cases hgb
                | cons _ _ => cases hgb
          | priv _ => cases hgb
        | _ => cases hgb

private theorem partialRepl_gadgetArg_bwd {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b : OpenTerm} (h : PartialRepl P lsB reg s b) :
    (∀ b', b.gadgetArg unary binary = some b' →
      ∃ s', s.gadgetArg unary binary = some s' ∧ PartialRepl P lsB reg s' b') ∧
    (b.gadgetArg unary binary = none → s.gadgetArg unary binary = none) := by
  constructor
  · intro b' hgb
    unfold OpenTerm.gadgetArg at hgb ⊢
    cases hspB : b.spine with
    | mk hd args' =>
      rw [hspB] at hgb
      cases hd with
      | const sh ls =>
        cases sh with
        | name nm =>
          obtain ⟨args, hspS, hfa⟩ := partialRepl_spine_constName_right h hspB
          cases args' with
          | nil => cases hgb
          | cons a' rest' =>
            cases rest' with
            | nil =>
              by_cases hc : unary.contains nm = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hgb; subst hgb
                cases hfa with
                | cons ha hnil =>
                  cases hnil
                  exact ⟨_, by rw [hspS]; dsimp only; rw [ite_eq_left hc], ha⟩
              · simp only [hc] at hgb; cases hgb
            | cons x' rest'' =>
              cases rest'' with
              | nil =>
                by_cases hc : binary.contains nm = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at hgb; subst hgb
                  cases hfa with
                  | cons ha hfa2 =>
                    cases hfa2 with
                    | cons _ hnil =>
                      cases hnil
                      exact ⟨_, by rw [hspS]; dsimp only; rw [ite_eq_left hc], ha⟩
                · simp only [hc] at hgb; cases hgb
              | cons _ _ => cases hgb
        | priv _ => cases hgb
      | _ => cases hgb
  · intro hnone
    cases hgs : s.gadgetArg unary binary with
    | none => rfl
    | some s' =>
      exfalso
      obtain ⟨b', hgb, _⟩ := (partialRepl_gadgetArg_fwd hnd hregFormer hg h).1 s' hgs
      rw [hnone] at hgb; cases hgb

theorem PartialRepl.unannotates_fwd {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b s' : OpenTerm} (h : PartialRepl P lsB reg s b) (hu : UnannotatesT unary binary s s') :
    ∃ b', UnannotatesT unary binary b b' ∧ PartialRepl P lsB reg s' b' := by
  induction hu generalizing b with
  | done hnone =>
    exact ⟨b, .done ((partialRepl_gadgetArg_fwd hnd hregFormer hg h).2 hnone), h⟩
  | strip hga _ ih =>
    obtain ⟨b₁, hgb₁, hpr₁⟩ := (partialRepl_gadgetArg_fwd hnd hregFormer hg h).1 _ hga
    obtain ⟨b', hub', hpr'⟩ := ih hpr₁
    exact ⟨b', .strip hgb₁ hub', hpr'⟩

theorem PartialRepl.unannotates_bwd {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b b' : OpenTerm} (h : PartialRepl P lsB reg s b) (hu : UnannotatesT unary binary b b') :
    ∃ s', UnannotatesT unary binary s s' ∧ PartialRepl P lsB reg s' b' := by
  induction hu generalizing s with
  | done hnone =>
    exact ⟨s, .done ((partialRepl_gadgetArg_bwd hnd hregFormer hg h).2 hnone), h⟩
  | strip hgb _ ih =>
    obtain ⟨s₁, hgs₁, hpr₁⟩ := (partialRepl_gadgetArg_bwd hnd hregFormer hg h).1 _ hgb
    obtain ⟨s', hus', hpr'⟩ := ih hpr₁
    exact ⟨s', .strip hgs₁ hus', hpr'⟩

/-! #### No-`.priv` collapse (9) and free-variable preservation (10) -/

private theorem openTerm_mentions_apps (heads : List SessionHead) (f : OpenTerm) (xs : List OpenTerm) :
    OpenTerm.mentions heads (f.apps xs) = false →
    OpenTerm.mentions heads f = false ∧ ∀ x ∈ xs, OpenTerm.mentions heads x = false := by
  induction xs generalizing f with
  | nil => intro h; exact ⟨h, fun _ hx => nomatch hx⟩
  | cons x xs ih =>
    intro h
    obtain ⟨hfx, hxs⟩ := ih (.app f x) h
    have ⟨hf, hx⟩ := Bool.or_eq_false_iff.mp hfx
    exact ⟨hf, fun y hy => (List.mem_cons.mp hy).elim (fun h' => h' ▸ hx) (hxs y)⟩

theorem PartialRepl.eq_of_no_priv {s b : OpenTerm} (h : PartialRepl P lsB reg s b)
    (hno : OpenTerm.mentions (List.ofFn fun a : Fin reg.length => SessionHead.priv a.val) b = false) :
    s = b := by
  match h with
  | @hit _ _ _ a _ _ _ =>
    exfalso
    have hhd := (openTerm_mentions_apps _ _ _ hno).1
    simp only [OpenTerm.mentions] at hhd
    have hmem : SessionHead.priv a.val ∈ List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val) :=
      List.mem_ofFn.mpr ⟨a, rfl⟩
    have htrue : (List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val)).contains (SessionHead.priv a.val) = true :=
      List.contains_iff_mem.mpr hmem
    rw [htrue] at hhd; cases hhd
  | .bound | .free | .sort | .const | .natLit | .strLit => rfl
  | .app hf ha =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hno
    exact congrArg₂ OpenTermH.app (PartialRepl.eq_of_no_priv hf h1) (PartialRepl.eq_of_no_priv ha h2)
  | .lam ht hb =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hno
    exact congrArg₂ OpenTermH.lam (PartialRepl.eq_of_no_priv ht h1) (PartialRepl.eq_of_no_priv hb h2)
  | .pi ht hb =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hno
    exact congrArg₂ OpenTermH.pi (PartialRepl.eq_of_no_priv ht h1) (PartialRepl.eq_of_no_priv hb h2)
  | .letE ht hv hb =>
    have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hno
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
    rw [PartialRepl.eq_of_no_priv ht h1, PartialRepl.eq_of_no_priv hv h2, PartialRepl.eq_of_no_priv hb h3]
  | .proj hs =>
    have ⟨_, h2⟩ := Bool.or_eq_false_iff.mp hno
    exact congrArg (OpenTermH.proj _ _) (PartialRepl.eq_of_no_priv hs h2)
termination_by sizeOf b

private theorem scopedT_apps_iff {xs : List Nat} (f : OpenTerm) (args : List OpenTerm) :
    ScopedT xs (f.apps args) ↔ ScopedT xs f ∧ ∀ a ∈ args, ScopedT xs a := by
  induction args generalizing f with
  | nil => simp [OpenTermH.apps]
  | cons a args ih =>
    simp only [OpenTermH.apps, List.foldl_cons]
    change ScopedT xs ((OpenTermH.app f a).apps args) ↔ _
    rw [ih]
    simp only [ScopedT, List.mem_cons, forall_eq_or_imp]
    tauto

theorem PartialRepl.scoped
    (hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams,
      (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p))
    {xs : List Nat} {s b : OpenTerm}
    (h : PartialRepl P lsB reg s b) (hs : ScopedT xs s) (hP : ∀ p ∈ P, p.1 ∈ xs) :
    ScopedT xs b := by
  match h with
  | @hit _ _ _ a rest_s rest_b hrest =>
    have ⟨_, hargsS⟩ := (scopedT_apps_iff _ _).mp hs
    rw [scopedT_apps_iff]
    refine ⟨trivial, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hyP | hyR
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hyP
      exact hP p hp
    · have hrestSc : ∀ {rs rb : List OpenTerm}, List.Forall₂ (PartialRepl P lsB reg) rs rb →
          (∀ x ∈ rs, ScopedT xs x ∧ sizeOf x < sizeOf ((OpenTermH.const (.name reg[a].key.containerOcc)
            (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
            (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))) →
          ∀ y ∈ rb, ScopedT xs y := by
        intro rs rb hfa
        induction hfa with
        | nil => intro _ _ hy; cases hy
        | cons hr htl ih =>
          intro hrs y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · have h0 := hrs _ (List.mem_cons_self ..)
            have _ := h0.2
            exact PartialRepl.scoped hregClosed hr h0.1 hP
          · exact ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) y hy'
      exact hrestSc hrest (fun x hx =>
        ⟨hargsS x (List.mem_append_right _ hx), sizeOf_lt_apps _ (List.mem_append_right _ hx)⟩) y hyR
  | .bound | .free | .sort | .const | .natLit | .strLit => exact hs
  | .app hf ha => exact ⟨PartialRepl.scoped hregClosed hf hs.1 hP, PartialRepl.scoped hregClosed ha hs.2 hP⟩
  | .lam ht hb => exact ⟨PartialRepl.scoped hregClosed ht hs.1 hP, PartialRepl.scoped hregClosed hb hs.2 hP⟩
  | .pi ht hb => exact ⟨PartialRepl.scoped hregClosed ht hs.1 hP, PartialRepl.scoped hregClosed hb hs.2 hP⟩
  | .letE ht hv hb =>
      exact ⟨PartialRepl.scoped hregClosed ht hs.1 hP,
        PartialRepl.scoped hregClosed hv hs.2.1 hP,
        PartialRepl.scoped hregClosed hb hs.2.2 hP⟩
  | .proj hs0 =>
    dsimp only [ScopedT] at hs ⊢
    exact PartialRepl.scoped hregClosed hs0 hs hP
termination_by sizeOf s

end Structural

/-! ### 3. Existential reading and conversion in `defAuxEnv` -/

section ReadsExists

private theorem openTerm_close_apps (priv : Nat → Name) (f : OpenTerm) (xs : List OpenTerm) :
    OpenTerm.close priv (f.apps xs) = (xs.map (OpenTerm.close priv)).foldl Term.app (OpenTerm.close priv f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem reads_foldl_term_app {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    (xs : List Term) (f : Term) {e : Expr ζ ps.length n}
    (hr : Reads E .all ρ ps hnd Ξ φ (xs.foldl Term.app f) e) :
    ∃ (ef : Expr ζ ps.length n) (ex : Fin xs.length → Expr ζ ps.length n),
      e = ef.apps ex ∧
      Reads E .all ρ ps hnd Ξ φ f ef ∧
      ∀ i : Fin xs.length, Reads E .all ρ ps hnd Ξ φ xs[i] (ex i) := by
  induction xs using List.reverseRecOn generalizing e with
  | nil =>
    exact ⟨e, Fin.elim0, rfl, hr, fun i => i.elim0⟩
  | append_singleton xs x ih =>
    rw [List.foldl_append] at hr
    change Reads E .all ρ ps hnd Ξ φ (.app (xs.foldl Term.app f) x) e at hr
    cases hr with
    | app hf ha =>
      rename_i e1 e2
      obtain ⟨ef, ex, rfl, hrf, hrxs⟩ := ih hf
      let ex' : Fin (xs ++ [x]).length → Expr ζ ps.length n := fun i =>
        if h : i.val < xs.length then ex ⟨i.val, h⟩ else e2
      refine ⟨ef, ex', ?_, hrf, ?_⟩
      · have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
        have happsCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
            (g : Expr ζ ps.length n) (ys : Fin k₁ → Expr ζ ps.length n),
            g.apps ys = g.apps (fun j : Fin k₂ => ys (j.cast hk.symm)) := fun hk _ _ => by subst hk; rfl
        rw [happsCast hlen]
        simp only [Expr.apps, Fin.foldl_succ_last]
        congr 1
        · apply congrArg (Expr.apps ef)
          funext j
          have hlt : j.val < xs.length := j.isLt
          simp only [ex', Fin.val_cast, Fin.val_castSucc, hlt, ↓reduceDIte]
        · have hnot : ¬ xs.length < xs.length := Nat.lt_irrefl _
          simp only [ex', Fin.val_cast, Fin.val_last, hnot, ↓reduceDIte]
      · intro i
        by_cases hlt : i.val < xs.length
        · simp only [ex', hlt, ↓reduceDIte, Fin.getElem_fin, List.getElem_append_left hlt]
          exact hrxs ⟨i.val, hlt⟩
        · have heq : i.val = xs.length := by have := i.isLt; simp at this; omega
          simp only [ex', hlt, ↓reduceDIte, Fin.getElem_fin]
          rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          simp only [show i.val - xs.length = 0 by omega, List.getElem_cons_zero]
          exact ha

private theorem reads_foldl_term_app_mk {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    (xs : List Term) (f : Term) (ef : Expr ζ ps.length n)
    (ex : Fin xs.length → Expr ζ ps.length n)
    (hrf : Reads E .all ρ ps hnd Ξ φ f ef)
    (hrx : ∀ i : Fin xs.length, Reads E .all ρ ps hnd Ξ φ xs[i] (ex i)) :
    Reads E .all ρ ps hnd Ξ φ (xs.foldl Term.app f) (ef.apps ex) := by
  induction xs using List.reverseRecOn with
  | nil => exact hrf
  | append_singleton xs x ih =>
    rw [List.foldl_append]
    change Reads E .all ρ ps hnd Ξ φ (.app (xs.foldl Term.app f) x) (ef.apps ex)
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have happsCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
        (g : Expr ζ ps.length n) (ys : Fin k₁ → Expr ζ ps.length n),
        g.apps ys = g.apps (fun j : Fin k₂ => ys (j.cast hk.symm)) := fun hk _ _ => by subst hk; rfl
    rw [happsCast hlen]
    simp only [Expr.apps, Fin.foldl_succ_last]
    refine .app (ih (fun j => ex (j.castSucc.cast hlen.symm)) (fun j => ?_)) ?_
    · have h1 := hrx (j.castSucc.cast hlen.symm)
      simpa only [Fin.getElem_fin, Fin.val_cast, Fin.val_castSucc, List.getElem_append_left j.isLt] using h1
    · have h1 := hrx ((Fin.last xs.length).cast hlen.symm)
      simpa only [Fin.getElem_fin, Fin.val_cast, Fin.val_last,
        List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] using h1

private theorem defeq_apps_congr {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k) (B : Expr ζ ℓ k)
      {f₁ f₂ : Expr ζ ℓ n} {xs₁ xs₂ : Fin k → Expr ζ ℓ n},
      (E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi B).wkClosed) →
      (∀ i : Fin k, E[Γ] ⊢ xs₁ i ≡ xs₂ i :
        (Δ.entry (p := i.val) (Nat.zero_le _) i.isLt).subst (fun j : Fin i.val => xs₁ ⟨j.val, by omega⟩)) →
      (E[Γ] ⊢ f₁.apps xs₁ ≡ f₂.apps xs₂ : B.subst xs₁)
  | 0, Δ, B, f₁, f₂, xs₁, xs₂, hf, _ => by
    cases Δ with
    | nil =>
      have hsub : B.wkClosed = B.subst xs₁ := by
        rw [Expr.wkClosed_eq_rename, ← Expr.subst_id (e := B.rename _), Expr.rename_subst]
        congr 1; funext v; exact v.elim0
      simpa [Expr.apps, hsub] using hf
  | k + 1, Δ, B, f₁, f₂, xs₁, xs₂, hf, hxs => by
    cases Δ with
    | snoc Δ' A =>
      have h1 := defeq_apps_congr hE hΓ Δ' (.forallE A B)
        (xs₁ := fun j : Fin k => xs₁ j.castSucc) (xs₂ := fun j : Fin k => xs₂ j.castSucc)
        hf (fun i => by simpa [Ctx.entry_snoc_of_lt] using hxs i.castSucc)
      have hlast : E[Γ] ⊢ xs₁ (Fin.last k) ≡ xs₂ (Fin.last k) : A.subst (fun j : Fin k => xs₁ j.castSucc) := by
        have h := hxs (Fin.last k)
        have hsub : (fun j : Fin k => xs₁ ⟨j.val, by omega⟩) = (fun j : Fin k => xs₁ j.castSucc) := by
          funext j; rfl
        simpa [Ctx.entry_snoc_self, hsub] using h
      have happ := app_typed_congr h1 hlast
      have hinst : (B.subst (Subst.lift (fun j : Fin k => xs₁ j.castSucc))).inst (xs₁ (Fin.last k)) = B.subst xs₁ := by
        rw [Expr.inst_subst_lift]
        congr 1; funext v
        cases v using Fin.lastCases with
        | last => simp [Subst.extend_last]
        | cast j => simp [Subst.extend_castSucc]
      rw [hinst] at happ
      simpa [Expr.apps, Fin.foldl_succ_last] using happ

private theorem ctx_lam_castEnd_eq {ζ : Sigs} {ℓ a b₁ b₂ : Nat} (h : b₁ = b₂)
    (Δ : Ctx ζ ℓ a b₁) (e : Expr ζ ℓ b₁) :
    Ctx.lam (h ▸ e) (Δ.castEnd h) = Ctx.lam e Δ := by
  subst h; rfl

/-- In `bev.fe.pubEnv[bev.fe.paramsUp b.types.length]`, `restoreTerm` applied to the parameter
variables is definitionally equal to `indHeadSpec` applied to `e.d`. -/
private theorem restoreTerm_apps_eq_indHeadSpec_pub (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢
      (restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param).wkClosed.apps
        (fun q : Fin bev.fe.np => .var q) ≡
      (indHeadSpec bev.fe.pubEnv (e.η.map prePub) e.sort e.us).term.wkClosed.apps e.d :
      ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).pi (.sort bev.fe.level) := by
  intro e prePub
  let ℓ₀ := syn.universes.length
  let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl b.types.length)
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ b.types.length (Nat.le_refl b.types.length)
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hΓp : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok := by
    have h := (bev.fe.params_wf.map prePubEnv).appendCtxWF .nil
    rw [hprePubSigs] at h; simpa [FormerEv.paramsUp] using h
  have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub :=
    (congrArg Entry.block (axEnvAux_get_base P.E _ b.types.length (Nat.le_refl b.types.length) e.η)).trans
      (Entry.block_map _ _)
  let B_pub := (bev.fe.pubEnv.get (e.η.map prePub)).block
  have hlvl : B_pub.level{e.us} = bev.fe.level := by
    dsimp only [B_pub]; rw [hblkPub]; exact e.level_eq
  -- 1. Partial β-reduction of `restoreTerm` applied to `Subst.id`:
  have hts : toSortIdx b.types.length syn.registry.length (Fin.natAdd b.types.length a) = .inr a := by
    unfold toSortIdx
    have hnot : ¬ (b.types.length + a.val < b.types.length) := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
    exact congrArg Sum.inr (Fin.ext (by simp))
  have hΔ₁_wf : TeleWF bev.fe.pubEnv (fun _ => True) .nil (bev.fe.paramsUp b.types.length) := by
    have h := bev.fe.params_wf.map prePubEnv
    simpa [FormerEv.paramsUp, hprePubSigs] using h
  have hΔ₂_wf : TeleWF bev.fe.pubEnv (fun _ => True) (bev.fe.paramsUp b.types.length)
      ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub) := by
    have h := (bev.fe.indices_wf (Fin.natAdd b.types.length a)).map prePubEnv
    simpa [FormerEv.paramsUp, hprePubSigs] using h
  have hΓfull : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub] ⊢ ok :=
    hΔ₂_wf.appendCtxWF hΓp
  let bodyR : Expr (famAxSigs P.ζ ℓ₀ b.types.length) ℓ₀ (bev.fe.np + bev.fe.nidx (Fin.natAdd b.types.length a)) :=
    .ind (e.η.map prePub) e.sort e.us
      (fun q => (e.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
      (fun i => .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩)
  have hbodyR_ty : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub] ⊢
      bodyR : .sort bev.fe.level := by
    have hsubP : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub] ⊢
        (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) ⊣ bev.fe.paramsUp b.types.length := fun v => by
      have hv := hΓfull.var ⟨v.val, by omega⟩
      have hget : ((bev.fe.paramsUp b.types.length).get v).subst (fun w : Fin bev.fe.np => .var ⟨w.val, by omega⟩) =
          (bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).get ⟨v.val, by omega⟩ := by
        rw [Ctx.get_eq_entry_rename (bev.fe.paramsUp b.types.length) v v.val v.isLt rfl]
        rw [Ctx.get_eq_entry_rename (bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub)
            ⟨v.val, by omega⟩ v.val (by omega) rfl]
        rw [Ctx.entry_append_left (bev.fe.paramsUp b.types.length) _ (Nat.zero_le _) v.isLt (by omega),
          Expr.rename_subst, ← Expr.subst_id (e := Expr.rename _ _), Expr.rename_subst]
        rfl
      rwa [hget]
    have hps : ∀ q : Fin e.J.nparams,
        bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub] ⊢
          (e.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) :
          B_pub.paramType e.us (fun q' => (e.d q').subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩)) q := fun q => by
      have hq := (entryEv_d_typed P b syn bev a q).substitution hsubP
      rwa [Inductive.paramType_subst] at hq
    have his : ∀ i : Fin (e.J.nindices e.sort),
        bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub] ⊢
          .var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩ :
          B_pub.indexType e.us e.sort
            (fun q' => (e.d q').subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
            (fun j => .var ⟨bev.fe.np + (j.cast e.nidx_eq).val, by have := (j.cast e.nidx_eq).isLt; omega⟩) i := fun i => by
      have hv := hΓfull.var ⟨bev.fe.np + (i.cast e.nidx_eq).val, by have := (i.cast e.nidx_eq).isLt; omega⟩
      have hteq := auxIdxEq_pub P b syn bev hlay a i
      dsimp only at hteq
      have hΓeq : (bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)).map prePub =
          bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub := by
        simp [FormerEv.paramsUp, prePub, Ctx.map_append]
      rw [hΓeq] at hteq
      exact hteq.conv hv
    have hind := Defeq.indDF hps his
    rwa [hlvl] at hind
  have hidWF : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ (fun q : Fin bev.fe.np => .var q) ⊣ bev.fe.paramsUp b.types.length := fun q => by
    change bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ .var q : ((bev.fe.paramsUp b.types.length).get q).subst Subst.id
    rw [Expr.subst_id]
    exact hΓp.var q
  have hbetaR := ctx_lam_wkClosed_apps_beta_partial (bev.fe.paramsUp b.types.length)
    ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub) bodyR (.sort bev.fe.level)
    (fun q : Fin bev.fe.np => .var q) hΔ₁_wf hΔ₂_wf .sortDF hbodyR_ty hidWF
  have hrestEq : restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param =
      (bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).lam bodyR := by
    unfold restoreTerm
    rw [hts]
    simp only [Ctx.instL_param, Ctx.map_append, FormerEv.paramsUp, prePub, e, bodyR, Expr.instL_param]
    congr 1; congr 1; funext k
    exact Level.ext fun ν => by simp
  rw [← hrestEq] at hbetaR
  have hsubstIdN : ∀ (k : Nat) (Δ : Ctx (famAxSigs P.ζ ℓ₀ b.types.length) ℓ₀ bev.fe.np (bev.fe.np + k)),
      Ctx.substN (fun q : Fin bev.fe.np => .var q) k Δ = Δ := by
    intro k Δ
    induction Δ using Tele.addInduction with
    | nil => rfl
    | snoc k' Δ' A ih =>
      simp only [Ctx.substN, ih]
      have hliftId : Subst.liftN (fun q : Fin bev.fe.np => (Expr.var q : Expr (famAxSigs P.ζ ℓ₀ b.types.length) ℓ₀ bev.fe.np)) k' =
          Subst.id := by
        funext v
        cases v using Fin.addCases with
        | left q => rw [subst_liftN_castAdd_rename]; rfl
        | right j => rw [Subst.liftN_var]; rfl
      rw [hliftId, Expr.subst_id]
  have hliftIdFull : Subst.liftN (fun q : Fin bev.fe.np => (Expr.var q : Expr (famAxSigs P.ζ ℓ₀ b.types.length) ℓ₀ bev.fe.np))
      (bev.fe.nidx (Fin.natAdd b.types.length a)) = Subst.id := by
    funext v
    cases v using Fin.addCases with
    | left q => rw [subst_liftN_castAdd_rename]; rfl
    | right j => rw [Subst.liftN_var]; rfl
  rw [hsubstIdN, hliftIdFull, Expr.subst_id, Expr.subst_id] at hbetaR
  -- 2. Partial β-reduction of `indHeadSpec` applied to `e.d`:
  have hBwf : InductiveWF bev.fe.pubEnv (e.η.map prePub) := hEnvPub.inductiveWF (e.η.map prePub)
  have hBΔ₁ : TeleWF bev.fe.pubEnv (fun _ => True) .nil (B_pub.params{e.us}) :=
    hBwf.params.instLevel (Q := fun _ => True) e.us fun _ => trivial
  have hBΔ₂ : TeleWF bev.fe.pubEnv (fun _ => True) (B_pub.params{e.us}) ((B_pub.indices e.sort){e.us}) :=
    (hBwf.indices e.sort).instLevel (Q := fun _ => True) e.us fun _ => trivial
  have hBΓfull : bev.fe.pubEnv[B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}] ⊢ ok :=
    hBΔ₂.appendCtxWF (by simpa using hBΔ₁.appendCtxWF .nil)
  let bodyI : Expr (famAxSigs P.ζ ℓ₀ b.types.length) ℓ₀ (e.J.nparams + e.J.nindices e.sort) :=
    .ind (e.η.map prePub) e.sort e.us
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i => .var ⟨e.J.nparams + i.val, by omega⟩)
  have hbodyI_ty : bev.fe.pubEnv[B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}] ⊢
      bodyI : .sort bev.fe.level := by
    have hps : ∀ q : Fin e.J.nparams,
        bev.fe.pubEnv[B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}] ⊢
          .var ⟨q.val, by omega⟩ : B_pub.paramType e.us (fun q' => .var ⟨q'.val, by omega⟩) q := fun q => by
      have hv := hBΓfull.var ⟨q.val, by omega⟩
      have hget : (B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}).get ⟨q.val, by omega⟩ =
          B_pub.paramType e.us (fun q' => .var ⟨q'.val, by omega⟩) q := by
        unfold Inductive.paramType
        rw [Ctx.get_eq_entry_rename (B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}) ⟨q.val, by omega⟩ q.val (by omega) rfl,
          Ctx.entry_append_left (B_pub.params{e.us}) _ (Nat.zero_le _) q.isLt (by omega),
          ← Ctx.entry_instL, ← Expr.subst_id (e := Expr.rename _ _), Expr.rename_subst]
        congr 1
      rwa [hget] at hv
    have his : ∀ i : Fin (e.J.nindices e.sort),
        bev.fe.pubEnv[B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}] ⊢
          .var ⟨e.J.nparams + i.val, by omega⟩ :
          B_pub.indexType e.us e.sort (fun q' => .var ⟨q'.val, by omega⟩)
            (fun j => .var ⟨e.J.nparams + j.val, by omega⟩) i := fun i => by
      have hv := hBΓfull.var ⟨e.J.nparams + i.val, by omega⟩
      have hget : (B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}).get ⟨e.J.nparams + i.val, by omega⟩ =
          B_pub.indexType e.us e.sort (fun q' => .var ⟨q'.val, by omega⟩)
            (fun j => .var ⟨e.J.nparams + j.val, by omega⟩) i := by
        unfold Inductive.indexType
        rw [Ctx.get_eq_entry_rename (B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us})
            ⟨e.J.nparams + i.val, by omega⟩ (e.J.nparams + i.val) (by omega) rfl,
          Ctx.entry_append_right (B_pub.params{e.us}) _ (by omega) (by omega),
          ← Ctx.proj_eq_entry, Ctx.proj_instL, ← Expr.subst_id (e := Expr.rename _ _), Expr.rename_subst]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q => simp only [Subst.precomp, Subst.id, Fin.append_left]; congr 1
        | right j => simp only [Subst.precomp, Subst.id, Fin.append_right]; congr 1
      rwa [hget] at hv
    have hind := Defeq.indDF hps his
    rwa [hlvl] at hind
  have hd_wf : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ e.d ⊣ B_pub.params{e.us} :=
    entryEv_d_substWF P b syn bev a
  have hbetaI := ctx_lam_wkClosed_apps_beta_partial (B_pub.params{e.us}) ((B_pub.indices e.sort){e.us})
    bodyI (.sort bev.fe.level) e.d hBΔ₁ hBΔ₂ .sortDF hbodyI_ty hd_wf
  have hindSpecEq : (indHeadSpec bev.fe.pubEnv (e.η.map prePub) e.sort e.us).term =
      (B_pub.params{e.us} ++ (B_pub.indices e.sort){e.us}).lam bodyI := by
    simp only [indHeadSpec, HeadSpec.term, Inductive.argTele, Ctx.instL_append, B_pub, bodyI]
  rw [← hindSpecEq] at hbetaI
  -- 3. Equate the two β-reducts via `auxIdxEq_pub_ctxEquiv` + `ctx_lam_congr_ctxEquiv`!
  have hctxEq := auxIdxEq_pub_ctxEquiv P b syn bev hlay a
  dsimp only at hctxEq
  let Δ_B := Ctx.substN e.d (e.J.nindices e.sort) ((B_pub.indices e.sort){e.us})
  have hΔ_B_eq : Ctx.substN e.d (e.J.nindices e.sort) ((((P.E.get e.η).block.indices e.sort).map prePub){e.us}) = Δ_B := by
    dsimp only [Δ_B, B_pub]; rw [hblkPub]; rfl
  rw [hΔ_B_eq] at hctxEq
  have hbodyEq : bodyR = (congrArg (bev.fe.np + ·) e.nidx_eq) ▸ (bodyI.subst (Subst.liftN e.d (e.J.nindices e.sort))) := by
    have hgo : ∀ (m₂ : Nat) (hm : e.J.nindices e.sort = m₂),
        (congrArg (bev.fe.np + ·) hm) ▸ (bodyI.subst (Subst.liftN e.d (e.J.nindices e.sort))) =
        .ind (e.η.map prePub) e.sort e.us
          (fun q => (e.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
          (fun i => .var ⟨bev.fe.np + (i.cast hm).val, by have := (i.cast hm).isLt; omega⟩) := by
      intro m₂ hm; subst hm
      simp only [bodyI, Expr.subst_ind, Expr.subst_var]
      congr 1
      · funext q
        change Subst.liftN e.d (e.J.nindices e.sort) (Fin.castAdd (e.J.nindices e.sort) q) = _
        rw [subst_liftN_castAdd_rename, ← Expr.subst_id (e := (e.d q).rename _), Expr.rename_subst]
        rfl
      · funext i
        change Subst.liftN e.d (e.J.nindices e.sort) (Fin.natAdd e.J.nparams i) = _
        rw [Subst.liftN_var]
        rfl
    exact (hgo _ e.nidx_eq).symm
  have hlamEq : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢
      ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).lam bodyR ≡
      Ctx.lam (congrArg (bev.fe.np + ·) e.nidx_eq ▸ (bodyI.subst (Subst.liftN e.d (e.J.nindices e.sort))))
        (Δ_B.castEnd (congrArg (bev.fe.np + ·) e.nidx_eq)) :
      ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).pi (.sort bev.fe.level) :=
    ctx_lam_congr_ctxEquiv hEnvPub hctxEq hΓfull (hbodyEq ▸ hbodyR_ty)
  rw [ctx_lam_castEnd_eq (congrArg (bev.fe.np + ·) e.nidx_eq)] at hlamEq
  have hbetaI_cast : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢
      (indHeadSpec bev.fe.pubEnv (e.η.map prePub) e.sort e.us).term.wkClosed.apps e.d ≡
      Δ_B.lam (bodyI.subst (Subst.liftN e.d (e.J.nindices e.sort))) :
      ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).pi (.sort bev.fe.level) := by
    have hpiEq : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢
        Δ_B.pi (.sort bev.fe.level) ≡
        ((bev.fe.indices (Fin.natAdd b.types.length a)).map prePub).pi (.sort bev.fe.level) typ :=
      Defeq.uniqTy hEnvPub hΓp hbetaI.right hlamEq.right
    have hbetaI' : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢
        (indHeadSpec bev.fe.pubEnv (e.η.map prePub) e.sort e.us).term.wkClosed.apps e.d ≡
        Δ_B.lam (bodyI.subst (Subst.liftN e.d (e.J.nindices e.sort))) :
        Δ_B.pi (.sort bev.fe.level) := by
      simpa [Δ_B] using hbetaI
    exact hpiEq.conv hbetaI'
  exact (hbetaR.trans hlamEq).trans hbetaI_cast.symm

private theorem openAtDepth_shift_step {xs : List Nat} (cb : Nat) (u : OpenTerm) :
    openAtDepth (cb + 1) xs u =
      u.mapVars (fun d i => if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
          .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega)) else .bound i)
        (fun _ x => .free x) 1 := by
  have hgo : ∀ (u : OpenTerm) (d : Nat),
      u.mapVars (fun d' i => if h : cb + 1 + d' ≤ i ∧ i - (cb + 1 + d') < xs.length then
          .free (xs[xs.length - 1 - (i - (cb + 1 + d'))]'(by omega)) else .bound i)
        (fun _ x => .free x) d =
      u.mapVars (fun d' i => if h : cb + d' ≤ i ∧ i - (cb + d') < xs.length then
          .free (xs[xs.length - 1 - (i - (cb + d'))]'(by omega)) else .bound i)
        (fun _ x => .free x) (d + 1) := fun u => by
    induction u with
    | bound i => intro d; simp only [OpenTermH.mapVars, show cb + (d + 1) = cb + 1 + d by omega]
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
    | app _ _ ih1 ih2 => intro d; exact congrArg₂ OpenTermH.app (ih1 d) (ih2 d)
    | lam _ _ ih1 ih2 => intro d; exact congrArg₂ OpenTermH.lam (ih1 d) (ih2 (d + 1))
    | pi _ _ ih1 ih2 => intro d; exact congrArg₂ OpenTermH.pi (ih1 d) (ih2 (d + 1))
    | letE _ _ _ ih1 ih2 ih3 => intro d; simp only [OpenTermH.mapVars, ih1 d, ih2 d, ih3 (d + 1)]
    | proj o i _ ih => intro d; exact congrArg (OpenTermH.proj o i) (ih d)
  exact hgo u 0

private theorem openAtDepth_closedAt_pr {xs : List Nat} :
    ∀ {t : OpenTerm} (cb : Nat), t.ClosedAt (cb + xs.length) → (openAtDepth cb xs t).ClosedAt cb
  | .bound i, cb, h => by
    simp only [openAtDepth, OpenTermH.mapVars]
    split
    · trivial
    · rename_i hn
      simp only [OpenTermH.ClosedAt] at h ⊢
      omega
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .app f a, cb, ⟨hf, ha⟩ => ⟨openAtDepth_closedAt_pr (t := f) cb hf, openAtDepth_closedAt_pr (t := a) cb ha⟩
  | .lam t b, cb, ⟨ht, hb⟩ => by
    refine ⟨openAtDepth_closedAt_pr (t := t) cb ht, ?_⟩
    have h2 := openAtDepth_closedAt_pr (t := b) (cb + 1) (by rwa [show cb + 1 + xs.length = cb + xs.length + 1 by omega])
    simpa only [openAtDepth, OpenTermH.mapVars, ← openAtDepth_shift_step cb b] using h2
  | .pi t b, cb, ⟨ht, hb⟩ => by
    refine ⟨openAtDepth_closedAt_pr (t := t) cb ht, ?_⟩
    have h2 := openAtDepth_closedAt_pr (t := b) (cb + 1) (by rwa [show cb + 1 + xs.length = cb + xs.length + 1 by omega])
    simpa only [openAtDepth, OpenTermH.mapVars, ← openAtDepth_shift_step cb b] using h2
  | .letE t v b, cb, ⟨ht, hv, hb⟩ => by
    refine ⟨openAtDepth_closedAt_pr (t := t) cb ht, openAtDepth_closedAt_pr (t := v) cb hv, ?_⟩
    have h2 := openAtDepth_closedAt_pr (t := b) (cb + 1) (by rwa [show cb + 1 + xs.length = cb + xs.length + 1 by omega])
    simpa only [openAtDepth, OpenTermH.mapVars, ← openAtDepth_shift_step cb b] using h2
  | .proj _ _ s, cb, hs => openAtDepth_closedAt_pr (t := s) cb hs

private theorem openTerm_closedAt_of_close_toOpen (priv : Nat → Name) :
    ∀ {t : OpenTerm} {d : Nat}, (OpenTerm.close priv t).toOpen.ClosedAt d → t.ClosedAt d
  | .bound _, _, h => h
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .app _ _, _, ⟨hf, ha⟩ =>
      ⟨openTerm_closedAt_of_close_toOpen priv hf, openTerm_closedAt_of_close_toOpen priv ha⟩
  | .lam _ _, _, ⟨ht, hb⟩ =>
      ⟨openTerm_closedAt_of_close_toOpen priv ht, openTerm_closedAt_of_close_toOpen priv hb⟩
  | .pi _ _, _, ⟨ht, hb⟩ =>
      ⟨openTerm_closedAt_of_close_toOpen priv ht, openTerm_closedAt_of_close_toOpen priv hb⟩
  | .letE _ _ _, _, ⟨ht, hv, hb⟩ =>
      ⟨openTerm_closedAt_of_close_toOpen priv ht,
        openTerm_closedAt_of_close_toOpen priv hv,
        openTerm_closedAt_of_close_toOpen priv hb⟩
  | .proj _ _ s, _, hs => openTerm_closedAt_of_close_toOpen priv (t := s) hs

private theorem pubToDefAuxAux_sigs_pr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ (k : Nat) (hk : k ≤ syn.registry.length),
      (pubToDefAuxAux P b syn bev k hk).sigs =
        defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k
  | 0, _ => rfl
  | k + 1, hk => congrArg Sigs.Prefix.step (pubToDefAuxAux_sigs_pr P b syn bev k (Nat.le_of_succ_le hk))

private theorem pubToDefAux_sigs_pr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (pubToDefAux P b syn bev).sigs =
      defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length :=
  pubToDefAuxAux_sigs_pr P b syn bev syn.registry.length le_rfl

private theorem expr_map_step_defAuxSigPre_pr {ζ₀ : Sigs} {ℓ₀ k n : Nat}
    (e : Expr ζ₀ ℓ₀ n) :
    (e.map (defAuxSigPre ζ₀ ℓ₀ k)).map (Sigs.Prefix.step (sig := .const .def ℓ₀) .refl) =
      e.map (defAuxSigPre ζ₀ ℓ₀ (k + 1)) :=
  ((Expr.functor ℓ₀ n).map_comp_apply (defAuxSigPre ζ₀ ℓ₀ k) (.step .refl) e).symm

private theorem defAuxEnvAux_get_aux_pr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ (k : Nat) (hk : k ≤ syn.registry.length) (a : Fin k),
      let a' : Fin syn.registry.length := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩
      (defAuxEnvAux P b syn bev k hk).get (defAuxHeadAux _ syn.universes.length k a) =
        .def (((bev.fe.teleTypes (Fin.natAdd b.types.length a')).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)).map
            (defAuxSigPre _ syn.universes.length k))
          ((restoreTerm P b syn bev (Fin.natAdd b.types.length a') Level.param).map
            (defAuxSigPre _ syn.universes.length k))
  | 0, _, a => a.elim0
  | k + 1, hk, a => by
    unfold defAuxHeadAux
    by_cases heq : a.val = k
    · simp only [heq, ↓reduceDIte]
      rcases a with ⟨av, hlt⟩
      simp only at heq; subst heq
      change Entry.map (.step .refl) (.def _ _) = _
      simp only [Entry.map, expr_map_step_defAuxSigPre_pr]
      rfl
    · simp only [heq, ↓reduceDIte]
      have ih := defAuxEnvAux_get_aux_pr P b syn bev k (Nat.le_of_succ_le hk) ⟨a.val, by omega⟩
      change Entry.map (.step .refl) ((defAuxEnvAux P b syn bev k (Nat.le_of_succ_le hk)).get _) = _
      rw [ih]
      simp only [Entry.map, expr_map_step_defAuxSigPre_pr]
      rfl

private theorem partialRepl_hit_head_reads {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)}
    (hnp_n : bev.fe.np ≤ n)
    (hP_map : ∀ q : Fin bev.fe.np,
      φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
        some ⟨q.val, by omega⟩) :
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ
      (OpenTerm.close bev.priv ((OpenTermH.const (.priv a.val) (syn.universes.map ULevel.param)).apps
        (OpenTermH.vars syn.P)))
      ((Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)) := by
  let E := defAuxEnv P b syn bev
  let ρ := defAuxRoles P b syn bev
  let ℓ₀ := syn.universes.length
  have hPlen : syn.P.length = bev.fe.np := by
    have h1 : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq
    omega
  rw [openTerm_close_apps]
  have hlenV : ((OpenTermH.vars syn.P).map (OpenTerm.close bev.priv)).length = bev.fe.np := by
    simp [OpenTermH.vars, hPlen]
  have happsCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
      (g : Expr (defAuxSigs P b syn) ℓ₀ n) (ys : Fin k₁ → Expr (defAuxSigs P b syn) ℓ₀ n),
      g.apps ys = g.apps (fun j : Fin k₂ => ys (j.cast hk.symm)) := fun hk _ _ => by subst hk; rfl
  rw [happsCast hlenV.symm]
  refine reads_foldl_term_app_mk _ _ _ _ ?_ ?_
  · have hls : List.Forall₂ (ULevel.Denotes syn.universes) (syn.universes.map ULevel.param)
        ((List.finRange ℓ₀).map Level.param) := by
      simpa [List.map_map, ULevel.ofRaw] using ulevel_denotes_params syn.universes
    have hcoord : ρ.coord (bev.priv a.val) = some (.const .def ℓ₀ (defAuxHead P b syn a)) := by
      change defAuxCoord P b syn bev (bev.priv a.val) = _
      unfold defAuxCoord
      cases hf : (List.finRange syn.registry.length).find?
          (fun a' : Fin syn.registry.length => bev.priv a'.val == bev.priv a.val) with
      | none =>
        have hfalse := List.find?_eq_none.mp hf a (List.mem_finRange a)
        simp at hfalse
      | some a' =>
        have hbeq : (bev.priv a'.val == bev.priv a.val) = true :=
          List.find?_some (p := fun a' : Fin syn.registry.length => bev.priv a'.val == bev.priv a.val) hf
        have heq : a' = a := Fin.ext (bev.priv_inj (beq_iff_eq.mp hbeq))
        subst heq; rfl
    have hhd : ρ.head (bev.priv a.val) ((List.finRange ℓ₀).map Level.param) =
        some (.const (defAuxHead P b syn a) Level.param) := by
      simp only [Roles.head, Bind.bind, hcoord, Option.bind_some, Roles.denote,
        listToFinFun_finRange_param, Option.map_some]
    exact Reads.const hls hhd
  · intro i
    have hiLt : i.val < syn.P.length := by simp [OpenTermH.vars] at i; omega
    have hget : ((OpenTermH.vars syn.P).map (OpenTerm.close bev.priv))[i] = .free (syn.P[i.val]'hiLt).1 := by
      change (List.map (OpenTerm.close bev.priv) (List.map (fun b => OpenTermH.free b.1) syn.P))[i.val] = _
      rw [List.getElem_map, List.getElem_map]; rfl
    rw [hget]
    exact Reads.free (hP_map ⟨i.val, by omega⟩)

private theorem partialRepl_hit_head_ef {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {ef : Expr (defAuxSigs P b syn) syn.universes.length n}
    (hcoordEnt : P.ρ.coord (syn.registry[a]).key.containerOcc = some (.ind (bev.entry a).η (bev.entry a).sort))
    (husLen : ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw).length = (bev.entry a).J.nlevels)
    (husDen : ∀ i : Fin (bev.entry a).J.nlevels,
      ULevel.Denotes syn.universes (((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)[i.val]'(by omega)) ((bev.entry a).us i))
    (hrf : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ
      (.const (syn.registry[a]).key.containerOcc ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)) ef) :
    ef = (indHeadSpec (defAuxEnv P b syn bev) ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs)
      (bev.entry a).sort (bev.entry a).us).term.wkClosed := by
  let E := defAuxEnv P b syn bev
  let ρ := defAuxRoles P b syn bev
  let e := bev.entry a
  let preDef := (baseToDefAux P b syn bev).sigs
  cases hrf with
  | const hlsP hheadP =>
    rename_i lsP tP
    have hlsP_eq : lsP = (List.finRange e.J.nlevels).map e.us := by
      have hfa : List.Forall₂ (ULevel.Denotes syn.universes)
          ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)
          ((List.finRange e.J.nlevels).map e.us) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simpa [Fin.getElem_fin] using husLen, fun i h1 h2 => ?_⟩
        have hi : i < e.J.nlevels := by simp at h2; exact h2
        simpa [List.getElem_map, List.getElem_finRange] using husDen ⟨i, hi⟩
      exact ULevel.Denotes.list_det bev.universes_nodup hlsP hfa
    have hcoordDef : ρ.coord (syn.registry[a]).key.containerOcc = some (.ind (e.η.map preDef) e.sort) := by
      have h1 := (baseToDefAux_extends P b syn bev).coord_mono _ _ hcoordEnt
      simpa [RoleCoord.map, preDef] using h1
    have hltf : listToFinFun ((List.finRange e.J.nlevels).map e.us) e.J.nlevels = some e.us := by
      unfold listToFinFun; rw [dite_eq_left (by simp)]; congr 1; funext j; simp
    rw [hlsP_eq] at hheadP
    change ρ.head (syn.registry[a]).key.containerOcc _ = some tP at hheadP
    simp only [Roles.head, Bind.bind, hcoordDef, Option.bind_some, Roles.denote, hltf,
      Option.map_some, Option.some.injEq] at hheadP
    subst hheadP; rfl

private theorem partialRepl_hit_head_param_open {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length)
    (hPlen : syn.P.length = bev.fe.np)
    (hPnd : (syn.P.map Prod.fst).Nodup)
    (hdsLen : (syn.registry[a]).key.abstractedParams.length = (bev.entry a).J.nparams)
    (q : Fin (bev.entry a).J.nparams)
    (hrd_pub : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup (LocalContext.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
      (dexprToTerm bev.priv ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))) ((bev.entry a).d q)) :
    (dexprToOpen ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))).ClosedAt bev.fe.np ∧
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx ((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs))
      (localMapT (syn.P.map Prod.fst) bev.fe.np)
      (OpenTerm.close bev.priv (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))))
      (((bev.entry a).d q).map (pubToDefAux P b syn bev).sigs) := by
  let E := defAuxEnv P b syn bev
  let ρ := defAuxRoles P b syn bev
  let p := b.types.length
  let ℓ₀ := syn.universes.length
  let preP2D := (pubToDefAux P b syn bev).sigs
  have hq_lt : q.val < (syn.registry[a]).key.abstractedParams.length := by rw [hdsLen]; exact q.isLt
  have hcl_q : (dexprToOpen ((syn.registry[a]).key.abstractedParams[q.val]'hq_lt)).ClosedAt bev.fe.np := by
    have h := reads_closedAt hrd_pub
    exact openTerm_closedAt_of_close_toOpen bev.priv (by simpa [dexprToTerm, dexprToOpen] using term_toOpen_closedAt h)
  have hrd_def0 : Reads E .all ρ syn.universes bev.universes_nodup
      (LocalContext.ofCtx ((bev.fe.paramsUp p).map preP2D)) (fun _ => none)
      (dexprToTerm bev.priv ((syn.registry[a]).key.abstractedParams[q.val]'hq_lt)) (((bev.entry a).d q).map preP2D) := by
    have hmap : localTeleMap preP2D (LocalContext.ofCtx (bev.fe.paramsUp p)) =
        LocalContext.ofCtx ((bev.fe.paramsUp p).map preP2D) := by
      have hgo : ∀ {k : Nat} (Δ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 k),
          localTeleMap preP2D (LocalContext.ofCtx Δ) = LocalContext.ofCtx (Δ.map preP2D) := by
        intro k Δ; induction Δ with
        | nil => rfl
        | snoc _ _ ih => exact congrArg (fun Ξ => LocalContext.snocVar Ξ _) ih
      exact hgo _
    exact hmap ▸ Reads.map (pubToDefAux_extends P b syn bev) hrd_pub
  have hrd_open := (reads_openAtDepth_iff bev.universes_nodup bev.priv
    (xs := syn.P.map Prod.fst) (by simp [hPlen]) hPnd hcl_q).mp hrd_def0
  exact ⟨hcl_q, hrd_open⟩

private theorem partialRepl_hit_head_param_reads {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)}
    (hE : EnvWF (defAuxEnv P b syn bev))
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hPlen : syn.P.length = bev.fe.np)
    (hPnd : (syn.P.map Prod.fst).Nodup)
    (hP_map : ∀ q : Fin bev.fe.np,
      φ (syn.P[q.val]'(by omega)).1 = some ⟨q.val, by omega⟩)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (hΓpDef : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢ ok)
    (hdsLen : (syn.registry[a]).key.abstractedParams.length = (bev.entry a).J.nparams)
    (q : Fin (bev.entry a).J.nparams)
    (hrd_pub : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup (LocalContext.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
      (dexprToTerm bev.priv ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))) ((bev.entry a).d q)) :
    let e := bev.entry a
    let preP2D := (pubToDefAux P b syn bev).sigs
    let r : Ren bev.fe.np n := fun v => ⟨v.val, by omega⟩
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ
      (OpenTerm.close bev.priv (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))))
      (((e.d q).map preP2D).rename r) := by
  intro e preP2D r
  let E := defAuxEnv P b syn bev
  let p := b.types.length
  let ℓ₀ := syn.universes.length
  let pVars : Subst (defAuxSigs P b syn) ℓ₀ bev.fe.np m := fun q => .var ⟨q.val, by omega⟩
  have hq_lt : q.val < (syn.registry[a]).key.abstractedParams.length := by rw [hdsLen]; exact q.isLt
  obtain ⟨hcl_q, hrd_open⟩ := partialRepl_hit_head_param_open a hPlen hPnd hdsLen q hrd_pub
  have hsub : LocalTeleSubst E (LocalContext.ofCtx ((bev.fe.paramsUp p).map preP2D)) Ξ
      (fun v : Var (bev.fe.np + 0) => .var (Ren.liftN r 0 v)) pVars := by
    refine ⟨?_, fun v => ?_⟩
    · simpa [localTele_ofCtx_toCtx] using hparamWF
    · simp only [localTele_ofCtx_letSubst, Ren.liftN, Subst.id]
      exact (hparamVar v).symm
  have hφ : ∀ y v, localMapT (syn.P.map Prod.fst) bev.fe.np y = some v → φ y = some (r v) := by
    intro y v hy
    unfold localMapT at hy
    cases hidx : (syn.P.map Prod.fst).idxOf? y with
    | none => rw [hidx] at hy; cases hy
    | some idx =>
      rw [hidx] at hy
      dsimp only at hy
      split at hy
      · rename_i hlt
        injection hy with hv; subst hv
        have hget : (syn.P.map Prod.fst)[idx]'(by simp [hPlen]; exact hlt) = y :=
          (List.idxOf?_eq_some_iff.mp hidx).2.1
        simp only [List.getElem_map] at hget
        rw [← hget]
        exact hP_map ⟨idx, hlt⟩
      · cases hy
  have hty_q_def : E[(bev.fe.paramsUp p).map preP2D] ⊢ (e.d q).map preP2D :
      ((bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ ℓ₀ p))).block.paramType e.us e.d q).map preP2D :=
    (entryEv_d_typed P b syn bev a q).map (pubToDefAux P b syn bev)
  have hcl_open : (OpenTerm.close bev.priv (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'hq_lt))).toOpen.ClosedAt 0 :=
    term_toOpen_closedAt (openTerm_close_closedAt bev.priv (openAtDepth_closedAt_pr 0 (by simpa [hPlen] using hcl_q)))
  have hφ1 : (fun y => (localMapT (syn.P.map Prod.fst) bev.fe.np y).map (Fin.castAdd 0)) =
      localMapT (syn.P.map Prod.fst) bev.fe.np := by funext y; cases localMapT _ _ y <;> rfl
  have hφ2 : (fun y => (φ y).map (Fin.castAdd 0)) = φ := by funext y; cases φ y <;> rfl
  have hrd_ren := reads_rename_closedAt hE r hφ (d := 0)
    (Ξ₁ := LocalContext.ofCtx ((bev.fe.paramsUp p).map preP2D)) (Ξ₂ := Ξ) (τ := pVars)
    hcl_open (by simpa [localTele_ofCtx_toCtx] using hΓpDef) hsub
    (by rw [hφ1]; exact hrd_open)
    (by simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hty_q_def)
  simpa only [hφ2, Ren.liftN] using hrd_ren

private theorem partialRepl_hit_head_params {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)}
    (hE : EnvWF (defAuxEnv P b syn bev))
    (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hPlen : syn.P.length = bev.fe.np)
    (hPnd : (syn.P.map Prod.fst).Nodup)
    (hP_map : ∀ q : Fin bev.fe.np,
      φ (syn.P[q.val]'(by omega)).1 = some ⟨q.val, by omega⟩)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (hΓpDef : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢ ok)
    (hblkDef : ((defAuxEnv P b syn bev).get ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs)).block =
      (bev.fe.pubEnv.get ((bev.entry a).η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.map
        (pubToDefAux P b syn bev).sigs)
    {psLen : Nat} {e_ps : Fin psLen → Expr (defAuxSigs P b syn) syn.universes.length n}
    (hpsLen : psLen = (bev.entry a).J.nparams)
    (hdsLen : (syn.registry[a]).key.abstractedParams.length = (bev.entry a).J.nparams)
    (hrd_pub_all : ∀ q : Fin (bev.entry a).J.nparams,
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup (LocalContext.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
        (dexprToTerm bev.priv ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))) ((bev.entry a).d q))
    (hrps' : ∀ q : Fin (bev.entry a).J.nparams,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ
        (OpenTerm.close bev.priv (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [hdsLen]; exact q.isLt))))
        (e_ps (q.cast hpsLen.symm))) :
    let e := bev.entry a
    let preP2D := (pubToDefAux P b syn bev).sigs
    let preDef := (baseToDefAux P b syn bev).sigs
    let pVars : Subst (defAuxSigs P b syn) syn.universes.length bev.fe.np m := fun q => .var ⟨q.val, by omega⟩
    let d_def : Fin e.J.nparams → Expr (defAuxSigs P b syn) syn.universes.length m := fun q => ((e.d q).map preP2D).subst pVars
    let B_def := ((defAuxEnv P b syn bev).get (e.η.map preDef)).block
    ∀ q : Fin e.J.nparams,
      (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ d_def q ≡ (e_ps (q.cast hpsLen.symm)).subst Ξ.letSubst :
        ((B_def.params{e.us}).entry (p := q.val) (Nat.zero_le _) q.isLt).subst
          (fun j : Fin q.val => d_def ⟨j.val, by omega⟩) := by
  intro e preP2D preDef pVars d_def B_def q
  let E := defAuxEnv P b syn bev
  let p := b.types.length
  let ℓ₀ := syn.universes.length
  let prePub := famAxPrefix P.ζ ℓ₀ p
  let r : Ren bev.fe.np n := fun v => ⟨v.val, by omega⟩
  have hrd_ren := partialRepl_hit_head_param_reads a hE hnp_n hnp_m hPlen hPnd hP_map hparamVar hparamWF hΓpDef hdsLen q (hrd_pub_all q)
  have hrd_rhs := hrps' q
  have hty_q_def : E[(bev.fe.paramsUp p).map preP2D] ⊢ (e.d q).map preP2D :
      ((bev.fe.pubEnv.get (e.η.map prePub)).block.paramType e.us e.d q).map preP2D :=
    (entryEv_d_typed P b syn bev a q).map (pubToDefAux P b syn bev)
  have hrenSub : (((e.d q).map preP2D).rename r).subst Ξ.letSubst = d_def q := by
    rw [Expr.rename_subst]; congr 1; funext v; exact hparamVar v
  have hty_d : E[Ξ.toCtx] ⊢ d_def q :
      ((B_def.params{e.us}).entry (p := q.val) (Nat.zero_le _) q.isLt).subst
        (fun j : Fin q.val => d_def ⟨j.val, by omega⟩) := by
    have h1 := hty_q_def.substitution hparamWF
    have hpt : (((bev.fe.pubEnv.get (e.η.map prePub)).block.paramType e.us e.d q).map preP2D).subst pVars =
        ((B_def.params{e.us}).entry (p := q.val) (Nat.zero_le _) q.isLt).subst
          (fun j : Fin q.val => d_def ⟨j.val, by omega⟩) := by
      dsimp only [B_def]; rw [hblkDef]
      unfold Inductive.paramType
      rw [Expr.map_subst, Expr.subst_subst]
      dsimp only [Inductive.map]
      simp only [Ctx.map_instL, Ctx.entry_map, Ctx.entry_instL]
      congr 1
    rwa [hpt] at h1
  have huniq := reads_unique_defeq_gen hE hΓ (ctxEquiv_refl hΓ) (ctxEquiv_refl hΓ)
    (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
    (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
    hrd_ren hrd_rhs (by rwa [hrenSub])
  rwa [hrenSub] at huniq

private theorem partialRepl_hit_head_delta {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length)
    {m : Nat} {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 m}
    (hE : EnvWF (defAuxEnv P b syn bev))
    (hΓ : (defAuxEnv P b syn bev)[Γ] ⊢ ok)
    (hnp_m : bev.fe.np ≤ m)
    (hparamWF : (defAuxEnv P b syn bev)[Γ] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs) :
    let E := defAuxEnv P b syn bev
    let p := b.types.length
    let ℓ₀ := syn.universes.length
    let prePub := famAxPrefix P.ζ ℓ₀ p
    let preP2D := (pubToDefAux P b syn bev).sigs
    let pVars : Subst (defAuxSigs P b syn) ℓ₀ bev.fe.np m := fun q => .var ⟨q.val, by omega⟩
    E[Γ] ⊢
      (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps pVars ≡
      ((restoreTerm P b syn bev (Fin.natAdd p a) Level.param).map preP2D).wkClosed.apps pVars :
      ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D).subst pVars := by
  intro E p ℓ₀ prePub preP2D pVars
  have hpre_eq : (baseToDefAux P b syn bev).sigs = prePub.trans preP2D := sigsPrefix_eq _ _
  have hget := defAuxEnvAux_get_aux_pr P b syn bev syn.registry.length le_rfl a
  have hct : (E.get (defAuxHead P b syn a)).constType =
      (((bev.fe.paramsUp p).map preP2D).pi
        (((bev.fe.indices (Fin.natAdd p a)).map prePub).map preP2D |>.pi (.sort bev.fe.level))) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get
      (defAuxHeadAux _ ℓ₀ syn.registry.length a)).constType = _
    rw [hget]
    have hsigs : preP2D = defAuxSigPre (famAxSigs P.ζ ℓ₀ p) ℓ₀ syn.registry.length :=
      pubToDefAux_sigs_pr P b syn bev
    simp only [Entry.constType, FormerEv.teleTypes, FormerEv.paramsUp, Ctx.map_pi, tele_append_pi,
      prePub, hsigs, p]
    rfl
  have hval : (E.get (defAuxHead P b syn a)).defValue =
      (restoreTerm P b syn bev (Fin.natAdd p a) Level.param).map preP2D := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get
      (defAuxHeadAux _ ℓ₀ syn.registry.length a)).defValue = _
    rw [hget]
    have hsigs : preP2D = defAuxSigPre (famAxSigs P.ζ ℓ₀ p) ℓ₀ syn.registry.length :=
      pubToDefAux_sigs_pr P b syn bev
    simp only [Entry.defValue, hsigs, p, Fin.eta]
    rfl
  have hty_aux : E[.nil] ⊢ (E.get (defAuxHead P b syn a)).constType : .sort (bev.fe.uA (Fin.natAdd p a)) := by
    have h1 := ((bev.fe.A_conv (Fin.natAdd p a)).right.map (baseToDefAux P b syn bev))
    rw [hpre_eq] at h1
    change E[.nil] ⊢ (bev.fe.teleTypes (Fin.natAdd p a)).map (prePub.trans preP2D) : _ at h1
    have hmc : (bev.fe.teleTypes (Fin.natAdd p a)).map (prePub.trans preP2D) =
        ((bev.fe.teleTypes (Fin.natAdd p a)).map prePub).map preP2D :=
      (Expr.functor ℓ₀ 0).map_comp_apply prePub preP2D _
    rw [hmc] at h1
    have hct' : ((bev.fe.teleTypes (Fin.natAdd p a)).map prePub).map preP2D = (E.get (defAuxHead P b syn a)).constType := by
      rw [hct]; simp only [FormerEv.teleTypes, FormerEv.paramsUp, Ctx.map_pi, tele_append_pi]; rfl
    rwa [hct'] at h1
  have hval_ty : E[.nil] ⊢ (E.get (defAuxHead P b syn a)).defValue : (E.get (defAuxHead P b syn a)).constType := by
    have h1 := Defeq.map (pubToDefAux P b syn bev)
      ((restoreAxInst P b syn bev hlay).term_typed (Fin.natAdd p a) Level.param)
    rw [axEnvPrefix_sigs, Expr.instL_param] at h1
    simpa only [hval, hct, FormerEv.teleTypes, FormerEv.paramsUp, Ctx.map_pi, tele_append_pi,
      prePub, preP2D, p, E, ℓ₀, Ctx.map, Ctx.nil, Tele.map, Expr.map.sort, restoreAxInst] using h1
  have hdelta0 : E[Γ] ⊢
      (Expr.const (defAuxHead P b syn a) Level.param).wkClosed ≡
      ((restoreTerm P b syn bev (Fin.natAdd p a) Level.param).map preP2D).wkClosed :
      (((bev.fe.paramsUp p).map preP2D).pi
        ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D)).wkClosed := by
    have h := Defeq.delta (E := E) (Γ := Γ) (η := defAuxHead P b syn a) (ls := Level.param)
      (by rw [Expr.instL_param]; simpa [Expr.wkClosed, Expr.wkN, Expr.rename.sort] using hty_aux.wkClosed (Γ := Γ))
      (by rw [Expr.instL_param, Expr.instL_param]; exact hval_ty.wkClosed (Γ := Γ))
    rw [Expr.instL_param, Expr.instL_param, hval, hct] at h
    have hconstWk : (Expr.const (defAuxHead P b syn a) Level.param).wkClosed (n := m) =
        .const (defAuxHead P b syn a) Level.param := by simp
    rw [hconstWk]
    simpa only [Ctx.map_pi, Expr.map.sort] using h
  refine defeq_apps_congr hE hΓ ((bev.fe.paramsUp p).map preP2D)
    ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D)
    hdelta0 (fun q => ?_)
  have hq := hparamWF q
  have hproj : (((bev.fe.paramsUp p).map preP2D).entry (p := q.val) (Nat.zero_le _) q.isLt).subst
      (fun j : Fin q.val => pVars ⟨j.val, by omega⟩) =
      (((bev.fe.paramsUp p).map preP2D).get q).subst pVars := by
    rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Expr.rename_subst]
    rfl
  rwa [hproj]

private theorem partialRepl_hit_head_congr {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    (hE : EnvWF (defAuxEnv P b syn bev))
    (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hnp_m : bev.fe.np ≤ m)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (hblkDef : ((defAuxEnv P b syn bev).get ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs)).block =
      (bev.fe.pubEnv.get ((bev.entry a).η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.map
        (pubToDefAux P b syn bev).sigs)
    {e_ps' : Fin (bev.entry a).J.nparams → Expr (defAuxSigs P b syn) syn.universes.length n}
    (hd_eq : ∀ q : Fin (bev.entry a).J.nparams,
      (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
        (((bev.entry a).d q).map (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ≡
        (e_ps' q).subst Ξ.letSubst :
        ((((defAuxEnv P b syn bev).get ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs)).block.params{(bev.entry a).us}).entry
          (p := q.val) (Nat.zero_le _) q.isLt).subst
          (fun j : Fin q.val =>
            (((bev.entry a).d ⟨j.val, by omega⟩).map (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩))) :
    let E := defAuxEnv P b syn bev
    let p := b.types.length
    let ℓ₀ := syn.universes.length
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ ℓ₀ p
    let preP2D := (pubToDefAux P b syn bev).sigs
    let preDef := (baseToDefAux P b syn bev).sigs
    let pVars : Subst (defAuxSigs P b syn) ℓ₀ bev.fe.np m := fun q => .var ⟨q.val, by omega⟩
    let d_def : Fin e.J.nparams → Expr (defAuxSigs P b syn) ℓ₀ m := fun q => ((e.d q).map preP2D).subst pVars
    let B_def := (E.get (e.η.map preDef)).block
    (E[Ξ.toCtx] ⊢
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps d_def ≡
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps (fun q => (e_ps' q).subst Ξ.letSubst) :
      (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us})).subst d_def) ∧
    (E[Ξ.toCtx] ⊢
      ((restoreTerm P b syn bev (Fin.natAdd p a) Level.param).map preP2D).wkClosed.apps pVars ≡
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps d_def :
      ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D).subst pVars) := by
  intro E p ℓ₀ e prePub preP2D preDef pVars d_def B_def
  have hpre_eq : preDef = prePub.trans preP2D := sigsPrefix_eq _ _
  have hindSpecTy : E[Ξ.toCtx] ⊢ (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed :
      ((B_def.params{e.us}).pi (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us}))).wkClosed := by
    let H := indHeadSpec E (e.η.map preDef) e.sort e.us
    have ⟨hHtele, hHbody⟩ := indHeadSpec_wf (η := e.η.map preDef) (s := e.sort) (ls := e.us) hE
    have h0 : E[Ξ.toCtx] ⊢ H.term.wkClosed : H.type.wkClosed := H.term_hasType hHtele hHbody
    have htypeEq : H.type = (B_def.params{e.us}).pi (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us})) := by
      dsimp only [H, HeadSpec.type, indHeadSpec, Inductive.argTele, B_def]
      rw [Ctx.instL_append, tele_append_pi]
    rwa [htypeEq] at h0
  have hcongr_eps : E[Ξ.toCtx] ⊢
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps d_def ≡
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps (fun q => (e_ps' q).subst Ξ.letSubst) :
      (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us})).subst d_def :=
    defeq_apps_congr hE hΓ (B_def.params{e.us}) (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us}))
      hindSpecTy hd_eq
  have hrest_ind : E[Ξ.toCtx] ⊢
      ((restoreTerm P b syn bev (Fin.natAdd p a) Level.param).map preP2D).wkClosed.apps pVars ≡
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps d_def :
      ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D).subst pVars := by
    have h1 := ((restoreTerm_apps_eq_indHeadSpec_pub P b syn bev hlay a).map (pubToDefAux P b syn bev)).substitution hparamWF
    have hlhs : (((restoreTerm P b syn bev (Fin.natAdd p a) Level.param).wkClosed.apps
        (fun q : Fin bev.fe.np => .var q)).map preP2D).subst pVars =
        ((restoreTerm P b syn bev (Fin.natAdd p a) Level.param).map preP2D).wkClosed.apps pVars := by
      rw [Expr.map_apps, Expr.subst_apps, Expr.map_wkClosed, Expr.wkClosed_subst]
      rfl
    have hrhs : (((indHeadSpec bev.fe.pubEnv (e.η.map prePub) e.sort e.us).term.wkClosed.apps e.d).map preP2D).subst pVars =
        (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps d_def := by
      rw [Expr.map_apps, Expr.subst_apps, Expr.map_wkClosed, Expr.wkClosed_subst]
      congr 1
      have hterm : (indHeadSpec bev.fe.pubEnv (e.η.map prePub) e.sort e.us).term.map preP2D =
          (indHeadSpec E (e.η.map preDef) e.sort e.us).term := by
        simp only [indHeadSpec, HeadSpec.term, Inductive.argTele, Ctx.map_lam, Ctx.map_instL, Expr.map.ind, Expr.map.var]
        congr 1
        · congr 1; rw [hpre_eq]; exact ((Head.functor _).map_comp_apply _ _ e.η).symm
        · rw [hblkDef, Ctx.map_append]; rfl
      rw [hterm]
    rwa [hlhs, hrhs] at h1
  exact ⟨hcongr_eps, hrest_ind⟩

private theorem partialRepl_hit_head_finish {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {T_hd : Expr (defAuxSigs P b syn) syn.universes.length m}
    (hE : EnvWF (defAuxEnv P b syn bev))
    (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    {psLen : Nat} {e_ps : Fin psLen → Expr (defAuxSigs P b syn) syn.universes.length n}
    (hpsLen : psLen = (bev.entry a).J.nparams)
    (hty : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (((indHeadSpec (defAuxEnv P b syn bev) ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs) (bev.entry a).sort (bev.entry a).us).term.wkClosed).apps e_ps).subst Ξ.letSubst : T_hd)
    (hcongr_eps : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (indHeadSpec (defAuxEnv P b syn bev) ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs) (bev.entry a).sort (bev.entry a).us).term.wkClosed.apps
        (fun q => (((bev.entry a).d q).map (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)) ≡
      (indHeadSpec (defAuxEnv P b syn bev) ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs) (bev.entry a).sort (bev.entry a).us).term.wkClosed.apps
        (fun q => (e_ps (q.cast hpsLen.symm)).subst Ξ.letSubst) :
      (((((defAuxEnv P b syn bev).get ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs)).block.indices (bev.entry a).sort){(bev.entry a).us}).pi
        (.sort (((defAuxEnv P b syn bev).get ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs)).block.level){(bev.entry a).us})).subst
        (fun q => (((bev.entry a).d q).map (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)))
    (hrest_ind : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      ((restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param).map (pubToDefAux P b syn bev).sigs).wkClosed.apps
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ≡
      (indHeadSpec (defAuxEnv P b syn bev) ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs) (bev.entry a).sort (bev.entry a).us).term.wkClosed.apps
        (fun q => (((bev.entry a).d q).map (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)) :
      ((((bev.fe.indices (Fin.natAdd b.types.length a)).map (famAxPrefix P.ζ syn.universes.length b.types.length)).pi (.sort bev.fe.level)).map
        (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩))
    (hdelta_apps : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ≡
      ((restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param).map (pubToDefAux P b syn bev).sigs).wkClosed.apps
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) :
      ((((bev.fe.indices (Fin.natAdd b.types.length a)).map (famAxPrefix P.ζ syn.universes.length b.types.length)).pi (.sort bev.fe.level)).map
        (pubToDefAux P b syn bev).sigs).subst (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)) :
    (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (((indHeadSpec (defAuxEnv P b syn bev) ((bev.entry a).η.map (baseToDefAux P b syn bev).sigs) (bev.entry a).sort (bev.entry a).us).term.wkClosed).apps e_ps).subst Ξ.letSubst ≡
      ((Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)).subst Ξ.letSubst : T_hd := by
  let E := defAuxEnv P b syn bev
  let p := b.types.length
  let ℓ₀ := syn.universes.length
  let e := bev.entry a
  let prePub := famAxPrefix P.ζ ℓ₀ p
  let preP2D := (pubToDefAux P b syn bev).sigs
  let preDef := (baseToDefAux P b syn bev).sigs
  let pVars : Subst (defAuxSigs P b syn) ℓ₀ bev.fe.np m := fun q => .var ⟨q.val, by omega⟩
  let d_def : Fin e.J.nparams → Expr (defAuxSigs P b syn) ℓ₀ m := fun q => ((e.d q).map preP2D).subst pVars
  let B_def := (E.get (e.η.map preDef)).block
  let e_ps' : Fin e.J.nparams → Expr (defAuxSigs P b syn) ℓ₀ n := fun q => e_ps (q.cast hpsLen.symm)
  let e_b : Expr (defAuxSigs P b syn) ℓ₀ n :=
    (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
  have heb_sub : e_b.subst Ξ.letSubst = (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps pVars := by
    simp only [e_b, Expr.subst_apps, Expr.wkClosed_subst]
    congr 1; funext q; exact hparamVar q
  have hehd_sub : ((indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps e_ps).subst Ξ.letSubst =
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps (fun q => (e_ps' q).subst Ξ.letSubst) := by
    rw [Expr.subst_apps, Expr.wkClosed_subst]
    have happsCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
        (g : Expr (defAuxSigs P b syn) ℓ₀ m) (ys : Fin k₁ → Expr (defAuxSigs P b syn) ℓ₀ m),
        g.apps ys = g.apps (fun j : Fin k₂ => ys (j.cast hk.symm)) := fun hk _ _ => by subst hk; rfl
    exact happsCast hpsLen _ _
  have h1 : E[Ξ.toCtx] ⊢ (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps pVars ≡
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps d_def :
      ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D).subst pVars :=
    hdelta_apps.trans hrest_ind
  have hteq : E[Ξ.toCtx] ⊢
      ((((bev.fe.indices (Fin.natAdd p a)).map prePub).pi (.sort bev.fe.level)).map preP2D).subst pVars ≡
      (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us})).subst d_def typ :=
    Defeq.uniqTy hE hΓ h1.right hcongr_eps.left
  have hcomb : E[Ξ.toCtx] ⊢
      (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed.apps (fun q => (e_ps' q).subst Ξ.letSubst) ≡
      (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps pVars :
      (((B_def.indices e.sort){e.us}).pi (.sort B_def.level{e.us})).subst d_def :=
    hcongr_eps.symm.trans (hteq.conv h1).symm
  rw [hehd_sub] at hty ⊢
  rw [heb_sub]
  exact Defeq.retype hE hΓ hcomb hty

open scoped Model.ProofParts

start_proof partialRepl_hit_head_defeq {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {e_hd : Expr (defAuxSigs P b syn) syn.universes.length n}
    {T_hd : Expr (defAuxSigs P b syn) syn.universes.length m}
    (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hP_map : ∀ q : Fin bev.fe.np,
      φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
        some ⟨q.val, by omega⟩)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (hrd : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ
      (OpenTerm.close bev.priv ((OpenTermH.const (.name (syn.registry[a]).key.containerOcc)
          ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)).apps
        ((syn.registry[a]).key.abstractedParams.map (dexprOpenAt syn.P)))) e_hd)
    (hty : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_hd.subst Ξ.letSubst : T_hd) :
    let e_b : Expr (defAuxSigs P b syn) syn.universes.length n :=
      (Expr.const (defAuxHead P b syn a) Level.param).wkClosed.apps
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ
      (OpenTerm.close bev.priv ((OpenTermH.const (.priv a.val) (syn.universes.map ULevel.param)).apps
        (OpenTermH.vars syn.P))) e_b ∧
    ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_hd.subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T_hd) := by
  intro e_b
  have hrb := partialRepl_hit_head_reads hlay a hnp_n hP_map (Ξ := Ξ)
  refine ⟨hrb, ?_⟩
  rw [openTerm_close_apps] at hrd
  obtain ⟨ef, e_ps, hehdEq, hrf, hrps⟩ := reads_foldl_term_app _ _ hrd
  subst hehdEq
  clear * - hlay hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrf hrps hty

finish_proof partialRepl_hit_head_defeq := by
  let E := defAuxEnv P b syn bev
  let ρ := defAuxRoles P b syn bev
  let e := bev.entry a
  let p := b.types.length
  let ℓ₀ := syn.universes.length
  let prePub := famAxPrefix P.ζ ℓ₀ p
  let preP2D := (pubToDefAux P b syn bev).sigs
  let preDef := (baseToDefAux P b syn bev).sigs
  have hE : EnvWF E := defAuxEnv_envWF hlay
  have hPlen : syn.P.length = bev.fe.np := by
    have h1 : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq
    omega
  obtain ⟨hcoordEnt, ⟨husLen, husDen⟩, ⟨hargsLen, hargsRd⟩⟩ := bev.reads.2.2.2.2.2.1 a
  have hdsLen : (syn.registry[a]).key.abstractedParams.length = e.J.nparams := by
    simpa [List.length_map] using hargsLen
  -- Identify `ef = (indHeadSpec E (e.η.map preDef) e.sort e.us).term.wkClosed`
  have hef_eq := partialRepl_hit_head_ef a hcoordEnt husLen husDen hrf
  rw [hef_eq] at hty ⊢
  have hpsLen : (((syn.registry[a]).key.abstractedParams.map (dexprOpenAt syn.P)).map (OpenTerm.close bev.priv)).length =
      e.J.nparams := by rw [List.length_map, List.length_map]; exact hdsLen
  let e_ps' : Fin e.J.nparams → Expr (defAuxSigs P b syn) ℓ₀ n := fun q => e_ps (q.cast hpsLen.symm)
  have hPnd : (syn.P.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.val < bev.fe.np := by have := i.isLt; simp only [List.length_map] at this; omega
    have hj : j.val < bev.fe.np := by have := j.isLt; simp only [List.length_map] at this; omega
    have h1 := hP_map ⟨i.val, hi⟩
    have h2 := hP_map ⟨j.val, hj⟩
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    rw [hij] at h1
    rw [h1] at h2
    injection h2 with hfin
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hΓpPub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
    let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s)) p (Nat.le_refl p)
    have h := (bev.fe.params_wf.map prePubEnv).appendCtxWF .nil
    rw [axEnvPrefix_sigs] at h; simpa [FormerEv.paramsUp] using h
  have hΓpDef : E[(bev.fe.paramsUp p).map preP2D] ⊢ ok := hΓpPub.map (pubToDefAux P b syn bev)
  have hpre_eq : preDef = prePub.trans preP2D := sigsPrefix_eq _ _
  have hblkDef : (E.get (e.η.map preDef)).block = (bev.fe.pubEnv.get (e.η.map prePub)).block.map preP2D := by
    have h1 := Env.get_map (pubToDefAux P b syn bev) (e.η.map prePub)
    have h2 : (e.η.map prePub).map preP2D = e.η.map preDef := by
      rw [hpre_eq]; exact ((Head.functor _).map_comp_apply _ _ e.η).symm
    rw [h2] at h1
    rw [h1]; cases bev.fe.pubEnv.get (e.η.map prePub); rfl
  have hrps' : ∀ q : Fin e.J.nparams,
      Reads E .all ρ syn.universes bev.universes_nodup Ξ φ
        (OpenTerm.close bev.priv (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by omega)))) (e_ps' q) := by
    intro q
    have h := hrps (q.cast hpsLen.symm)
    simpa only [Fin.getElem_fin, List.getElem_map, Fin.val_cast] using h
  have hd_eq := partialRepl_hit_head_params a hE hΓ hnp_n hnp_m hPlen hPnd hP_map hparamVar hparamWF
    hΓpDef hblkDef hpsLen hdsLen (fun q => by simpa only [dexprToTerm, List.getElem_map] using (hargsRd q).1) hrps'
  obtain ⟨hcongr_eps, hrest_ind⟩ := partialRepl_hit_head_congr hlay a hE hΓ hnp_m hparamWF hblkDef hd_eq
  have hdelta_apps := partialRepl_hit_head_delta hlay a hE hΓ hnp_m hparamWF
  exact partialRepl_hit_head_finish a hE hΓ hnp_n hnp_m hparamVar hpsLen hty hcongr_eps hrest_ind hdelta_apps

private theorem reads_ctxEquiv_or_eq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ₁ Ξ₂ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ₁ : E[Ξ₁.toCtx] ⊢ ok) (hΓ₂ : E[Ξ₂.toCtx] ⊢ ok)
    (hctx : CtxEquiv E Ξ₁.toCtx Ξ₂.toCtx)
    (hsub : SubstEquiv E Ξ₁.toCtx Ξ₁.letSubst Ξ₂.letSubst)
    (hr : Reads E .all ρ ps hnd Ξ₁ φ t e)
    (hty : E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) :
    Reads E .all ρ ps hnd Ξ₂ φ t e := by
  induction hr with
  | bound hlt => exact .bound hlt
  | free hf => exact .free hf
  | sort hu => exact .sort hu
  | const hls hhd => exact .const hls hhd
  | natLit h => exact .natLit h
  | strLit h => exact .strLit h
  | app _ _ ihf iha =>
    obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
    exact .app (ihf hΓ₁ hΓ₂ hctx hsub hfTy) (iha hΓ₁ hΓ₂ hctx hsub haTy)
  | @lam n m Ξ₁ φ d b d' b' hd hb ihd ihb =>
    obtain ⟨rt, hbTy, hteq⟩ := Defeq.lam_inv hty hΓ₁
    obtain ⟨uPi, hpiTy⟩ := hteq.right
    obtain ⟨⟨u₁, hdTy⟩, _⟩ := Defeq.forallE_inv hpiTy
    have hdEq : E[Ξ₁.toCtx] ⊢ d'.subst Ξ₁.letSubst ≡ d'.subst Ξ₂.letSubst : .sort u₁ :=
      Defeq.subst_congr_or_eq hE hΓ₁ hsub hdTy
    have hΓ₁' : E[(Ξ₁.snocVar d').toCtx] ⊢ ok := hΓ₁.snoc ⟨u₁, hdTy⟩
    have hΓ₂' : E[(Ξ₂.snocVar d').toCtx] ⊢ ok := hΓ₂.snoc ⟨u₁, ctxEquiv_toRight hctx hdEq.right⟩
    have hctx' : CtxEquiv E (Ξ₁.snocVar d').toCtx (Ξ₂.snocVar d').toCtx :=
      .snoc hctx (.single ⟨u₁, hdEq⟩)
    exact .lam (ihd hΓ₁ hΓ₂ hctx hsub hdTy)
      (ihb hΓ₁' hΓ₂' hctx' (substEquiv_lift hsub) hbTy)
  | @pi n m Ξ₁ φ d b d' b' hd hb ihd ihb =>
    obtain ⟨⟨u₁, hdTy⟩, ⟨u₂, hbTy⟩⟩ := Defeq.forallE_inv hty
    have hdEq : E[Ξ₁.toCtx] ⊢ d'.subst Ξ₁.letSubst ≡ d'.subst Ξ₂.letSubst : .sort u₁ :=
      Defeq.subst_congr_or_eq hE hΓ₁ hsub hdTy
    have hΓ₁' : E[(Ξ₁.snocVar d').toCtx] ⊢ ok := hΓ₁.snoc ⟨u₁, hdTy⟩
    have hΓ₂' : E[(Ξ₂.snocVar d').toCtx] ⊢ ok := hΓ₂.snoc ⟨u₁, ctxEquiv_toRight hctx hdEq.right⟩
    have hctx' : CtxEquiv E (Ξ₁.snocVar d').toCtx (Ξ₂.snocVar d').toCtx :=
      .snoc hctx (.single ⟨u₁, hdEq⟩)
    exact .pi (ihd hΓ₁ hΓ₂ hctx hsub hdTy)
      (ihb hΓ₁' hΓ₂' hctx' (substEquiv_lift hsub) hbTy)
  | @letE n m Ξ₁ φ ty v b ty' v' b' htyR hv hb iht ihv ihb =>
    obtain ⟨rT, ⟨u₁, htyTy⟩, hvTy, hinstTy, _⟩ := Defeq.letE_inv hty hΓ₁
    have hvEq : E[Ξ₁.toCtx] ⊢ v'.subst Ξ₁.letSubst ≡ v'.subst Ξ₂.letSubst : ty'.subst Ξ₁.letSubst :=
      Defeq.subst_congr_or_eq hE hΓ₁ hsub hvTy
    have hbTy : E[(Ξ₁.snocLet ty' v').toCtx] ⊢ b'.subst (Ξ₁.snocLet ty' v').letSubst : rT := by
      simpa only [LocalContext.toCtx, LocalContext.letSubst, ← Expr.inst_subst_lift] using hinstTy
    exact .letE (iht hΓ₁ hΓ₂ hctx hsub htyTy) (ihv hΓ₁ hΓ₂ hctx hsub hvTy)
      (ihb hΓ₁ hΓ₂ hctx (substEquiv_extend hsub hvEq) hbTy)
  | @proj ι η n m Ξ₁ φ owner idx s s' sSort c hi ls vp ps_raw fieldIdx dec
      hco hdec huniq hlt hfi hs hsty hok hgp ihs =>
    rw [canonicalProjTerm_subst] at hty
    have ⟨hpsTy, _⟩ := canonicalProjTerm_typing_inv hE hty
    have hsEq := Defeq.subst_congr_or_eq hE hΓ₁ hsub hsty
    have hpsEq : ∀ p : Fin ι.nparams,
        E[Ξ₁.toCtx] ⊢ (ps_raw p).subst Ξ₁.letSubst ≡ (ps_raw p).subst Ξ₂.letSubst :
          (E.get η).block.paramType ls (fun q => (ps_raw q).subst Ξ₁.letSubst) p :=
      fun p => Defeq.subst_congr_or_eq hE hΓ₁ hsub (hpsTy p)
    have hindEq : E[Ξ₁.toCtx] ⊢
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim ≡
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ₂.letSubst) hi.elim :
        .sort (E.get η).block.level{ls} :=
      Defeq.indDF hpsEq (fun i => hi.elim i)
    have hsty₂ : E[Ξ₂.toCtx] ⊢ s'.subst Ξ₂.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ₂.letSubst) hi.elim :=
      ctxEquiv_toRight hctx (Defeq.defeqDF hindEq hsEq.right)
    exact .proj hco hdec huniq hlt hfi (ihs hΓ₁ hΓ₂ hctx hsub hsty) hsty₂ hok hgp

private theorem canonicalProjTerm_defeq_subject {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {hi : IsEmpty (Fin (ι.nindices s))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields}
    {maj₁ maj₂ T : Expr ζ ℓ n}
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps hi.elim)
    (ht : E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj₁ : T) :
    E[Γ] ⊢ canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj₁ ≡
      canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj₂ : T := by
  unfold canonicalProjTerm derivedProjTerm at ht ⊢
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁', hal, hps, hms, hmins, his, hmaj₁, hres, hteq⟩ := Defeq.recr_inv ht
  have hindEq : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps hi.elim : .sort (E.get η).block.level{ls} :=
    Defeq.indDF hps (fun i => hi.elim i)
  have hmaj_in : E[Γ] ⊢ maj₁' ≡ maj₂ : (E.get η).block.sortType η (.inl s) ls ps₁ is₁ :=
    hmaj₁.trans (Defeq.defeqDF hindEq.symm hmaj)
  have hres₂ := (hE.inductiveWF η).motiveResult_congr (.inl s) hΓ hps (hms (.inl s)) his hmaj_in
  have h1 := Defeq.recrDF hal hps hms hmins his hmaj₁ hres
  have h2 := Defeq.recrDF hal hps hms hmins his hmaj_in hres₂
  exact hteq.symm.conv (h1.symm.trans h2)

private theorem partialRepl_snocVar_invs {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)}
    (et : Expr (defAuxSigs P b syn) syn.universes.length n)
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hP_map : ∀ q : Fin bev.fe.np,
      φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
        some ⟨q.val, by omega⟩)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs) :
    (∀ q : Fin bev.fe.np,
      liftFree φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
        some ⟨q.val, by omega⟩) ∧
    (∀ q : Fin bev.fe.np, (Ξ.snocVar et).letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩) ∧
    ((defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q; simp only [liftFree, hP_map q, Option.map_some]; rfl
  · intro q
    change Ξ.letSubst.lift (Fin.castSucc ⟨q.val, by omega⟩) = _
    rw [Subst.lift_castSucc, hparamVar q]
    have hltm : q.val < m := by omega
    simp [Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, hltm]
  · intro q
    have hq := (hparamWF q).wk (et.subst Ξ.letSubst)
    have h1 : (Expr.var ⟨q.val, by omega⟩ : Expr (defAuxSigs P b syn) syn.universes.length m).wk =
        (Expr.var ⟨q.val, by omega⟩ : Expr (defAuxSigs P b syn) syn.universes.length (m + 1)) := by
      have hltm : q.val < m := by omega
      simp [Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, hltm]
    have h2 : ((((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs).get q).subst
        (fun q' : Fin bev.fe.np => (.var ⟨q'.val, by omega⟩ : Expr (defAuxSigs P b syn) syn.universes.length m))).wk =
        (((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs).get q).subst
          (fun q' : Fin bev.fe.np => (.var ⟨q'.val, by omega⟩ : Expr (defAuxSigs P b syn) syn.universes.length (m + 1))) := by
      rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
      congr 1; funext q'
      have hltm : q'.val < m := by omega
      change (Expr.var ⟨q'.val, by omega⟩ : Expr (defAuxSigs P b syn) syn.universes.length m).wk = _
      simp [Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, hltm]
    dsimp only at hq ⊢
    rw [h1, h2] at hq
    exact hq

private theorem partialRepl_reads_lam_finish {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {ty body : Term}
    {et et' : Expr (defAuxSigs P b syn) syn.universes.length n}
    {eb eb' : Expr (defAuxSigs P b syn) syn.universes.length (n + 1)}
    {T : Expr (defAuxSigs P b syn) syn.universes.length m}
    {rt : Expr (defAuxSigs P b syn) syn.universes.length (m + 1)}
    {uT uR : Level syn.universes.length}
    (hE : EnvWF (defAuxEnv P b syn bev)) (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (htTy : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ et.subst Ξ.letSubst : .sort uT)
    (hrTy : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ rt : .sort uR)
    (hteq : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ T ≡ .forallE (et.subst Ξ.letSubst) rt typ)
    (hrt' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup Ξ φ ty et')
    (hteq' : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ et.subst Ξ.letSubst ≡ et'.subst Ξ.letSubst : .sort uT)
    (hrb₁' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
      (Ξ.snocVar et) (liftFree φ) body eb')
    (hbeq : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ eb.subst (Ξ.snocVar et).letSubst ≡ eb'.subst (Ξ.snocVar et).letSubst : rt) :
    ∃ e_b, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (.lam ty body) e_b ∧
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ (Expr.lam et eb).subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T) := by
  have hΓ₁ : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ ok := hΓ.snoc ⟨uT, htTy⟩
  have hΓ₂ : (defAuxEnv P b syn bev)[(Ξ.snocVar et').toCtx] ⊢ ok := hΓ.snoc ⟨uT, hteq'.right⟩
  have hctx : CtxEquiv (defAuxEnv P b syn bev) (Ξ.snocVar et).toCtx (Ξ.snocVar et').toCtx :=
    .snoc (ctxEquiv_refl hΓ) (.single ⟨uT, hteq'⟩)
  have hrb₂' := reads_ctxEquiv_or_eq hE hΓ₁ hΓ₂ hctx (fun _ => .inl rfl) hrb₁' hbeq.right
  have hlam1 : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      .lam (et.subst Ξ.letSubst) (eb.subst Ξ.letSubst.lift) ≡
      .lam (et.subst Ξ.letSubst) (eb'.subst Ξ.letSubst.lift) :
      .forallE (et.subst Ξ.letSubst) rt :=
    Defeq.lamDF htTy hrTy hrTy hbeq hbeq
  have hlam2 : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      .lam (et.subst Ξ.letSubst) (eb'.subst Ξ.letSubst.lift) ≡
      .lam (et'.subst Ξ.letSubst) (eb'.subst Ξ.letSubst.lift) :
      .forallE (et.subst Ξ.letSubst) rt :=
    TypeEq.lam_dom (.single ⟨uT, hteq'⟩) hrTy hbeq.right
  exact ⟨.lam et' eb', .lam hrt' hrb₂', hteq.symm.conv (hlam1.trans hlam2)⟩

private theorem partialRepl_reads_pi_finish {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {ty body : Term}
    {et et' : Expr (defAuxSigs P b syn) syn.universes.length n}
    {eb eb' : Expr (defAuxSigs P b syn) syn.universes.length (n + 1)}
    {T : Expr (defAuxSigs P b syn) syn.universes.length m}
    {uT uB : Level syn.universes.length}
    (hE : EnvWF (defAuxEnv P b syn bev)) (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hty : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ (Expr.forallE et eb).subst Ξ.letSubst : T)
    (htTy : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ et.subst Ξ.letSubst : .sort uT)
    (hrt' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup Ξ φ ty et')
    (hteq' : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ et.subst Ξ.letSubst ≡ et'.subst Ξ.letSubst : .sort uT)
    (hrb₁' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
      (Ξ.snocVar et) (liftFree φ) body eb')
    (hbeq : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ eb.subst (Ξ.snocVar et).letSubst ≡ eb'.subst (Ξ.snocVar et).letSubst : .sort uB) :
    ∃ e_b, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (.pi ty body) e_b ∧
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ (Expr.forallE et eb).subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T) := by
  have hΓ₁ : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ ok := hΓ.snoc ⟨uT, htTy⟩
  have hΓ₂ : (defAuxEnv P b syn bev)[(Ξ.snocVar et').toCtx] ⊢ ok := hΓ.snoc ⟨uT, hteq'.right⟩
  have hctx : CtxEquiv (defAuxEnv P b syn bev) (Ξ.snocVar et).toCtx (Ξ.snocVar et').toCtx :=
    .snoc (ctxEquiv_refl hΓ) (.single ⟨uT, hteq'⟩)
  have hrb₂' := reads_ctxEquiv_or_eq hE hΓ₁ hΓ₂ hctx (fun _ => .inl rfl) hrb₁' hbeq.right
  exact ⟨.forallE et' eb', .pi hrt' hrb₂',
    Defeq.retype hE hΓ (Defeq.forallEDF hteq' hbeq (ctxEquiv_toRight hctx hbeq)) hty⟩

private theorem partialRepl_reads_letE_finish {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {ty v body : Term}
    {et ev et' ev' : Expr (defAuxSigs P b syn) syn.universes.length n}
    {eb eb' : Expr (defAuxSigs P b syn) syn.universes.length (n + 1)}
    {T rt : Expr (defAuxSigs P b syn) syn.universes.length m} {uT : Level syn.universes.length}
    (hE : EnvWF (defAuxEnv P b syn bev)) (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (htTy : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ et.subst Ξ.letSubst : .sort uT)
    (hvTy : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ev.subst Ξ.letSubst : et.subst Ξ.letSubst)
    (hbInst : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ (eb.subst Ξ.letSubst.lift).inst (ev.subst Ξ.letSubst) : rt)
    (hteq : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ T ≡ rt typ)
    (hrt' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup Ξ φ ty et')
    (hteq' : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ et.subst Ξ.letSubst ≡ et'.subst Ξ.letSubst : .sort uT)
    (hrv' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup Ξ φ v ev')
    (hveq : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ev.subst Ξ.letSubst ≡ ev'.subst Ξ.letSubst : et.subst Ξ.letSubst)
    (hrb₁' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
      (Ξ.snocLet et ev) (liftFree φ) body eb')
    (hbeq : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ eb.subst (Ξ.snocLet et ev).letSubst ≡ eb'.subst (Ξ.snocLet et ev).letSubst : rt) :
    ∃ e_b, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (.letE ty v body) e_b ∧
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ (Expr.letE et ev eb).subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T) := by
  have hsubLet : SubstEquiv (defAuxEnv P b syn bev) Ξ.toCtx
      (Ξ.snocLet et ev).letSubst (Ξ.snocLet et' ev').letSubst :=
    substEquiv_extend (fun _ => .inl rfl) hveq
  have hrb₂' := reads_ctxEquiv_or_eq (Ξ₁ := Ξ.snocLet et ev) (Ξ₂ := Ξ.snocLet et' ev')
    hE hΓ hΓ (ctxEquiv_refl hΓ) hsubLet hrb₁' hbeq.right
  have hbSubEq : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      eb'.subst (Ξ.snocLet et ev).letSubst ≡ eb'.subst (Ξ.snocLet et' ev').letSubst : rt :=
    Defeq.subst_congr_or_eq hE hΓ hsubLet hbeq.right
  have ⟨l₂, hrt⟩ := hbInst.regular
  have hζ1 : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      .letE (et.subst Ξ.letSubst) (ev.subst Ξ.letSubst) (eb.subst Ξ.letSubst.lift) ≡
      eb.subst (Ξ.snocLet et ev).letSubst : rt := by
    have h := Defeq.zeta htTy hvTy hrt hbInst
    simpa only [LocalContext.letSubst, ← Expr.inst_subst_lift] using h
  have hbInst' : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (eb'.subst Ξ.letSubst.lift).inst (ev'.subst Ξ.letSubst) : rt := by
    simpa only [LocalContext.letSubst, ← Expr.inst_subst_lift] using hbSubEq.right
  have hζ2 : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      .letE (et'.subst Ξ.letSubst) (ev'.subst Ξ.letSubst) (eb'.subst Ξ.letSubst.lift) ≡
      eb'.subst (Ξ.snocLet et' ev').letSubst : rt := by
    have h := Defeq.zeta hteq'.right (.defeqDF hteq' hveq.right) hrt hbInst'
    simpa only [LocalContext.letSubst, ← Expr.inst_subst_lift] using h
  exact ⟨.letE et' ev' eb', .letE hrt' hrv' hrb₂',
    hteq.symm.conv (hζ1.trans ((hbeq.trans hbSubEq).trans hζ2.symm))⟩

private theorem partialRepl_reads_fold {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)}
    {rs rb : List OpenTerm}
    (hfa : List.Forall₂ (PartialRepl syn.P (syn.universes.map .param) syn.registry) rs rb)
    (harg : ∀ {x y : OpenTerm}, x ∈ rs → PartialRepl syn.P (syn.universes.map .param) syn.registry x y →
      ∀ {ex : Expr (defAuxSigs P b syn) syn.universes.length n}
        {Tx : Expr (defAuxSigs P b syn) syn.universes.length m},
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (x.close bev.priv) ex →
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ex.subst Ξ.letSubst : Tx) →
      ∃ ey, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (y.close bev.priv) ey ∧
        ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ex.subst Ξ.letSubst ≡ ey.subst Ξ.letSubst : Tx))
    {f_s f_b : OpenTerm}
    (hstart : ∀ {e_fs : Expr (defAuxSigs P b syn) syn.universes.length n}
       {Tf : Expr (defAuxSigs P b syn) syn.universes.length m},
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (f_s.close bev.priv) e_fs →
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_fs.subst Ξ.letSubst : Tf) →
      ∃ e_fb, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (f_b.close bev.priv) e_fb ∧
        ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_fs.subst Ξ.letSubst ≡ e_fb.subst Ξ.letSubst : Tf))
    {e_all : Expr (defAuxSigs P b syn) syn.universes.length n}
    {T_all : Expr (defAuxSigs P b syn) syn.universes.length m}
    (hrdAll : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (OpenTerm.close bev.priv (f_s.apps rs)) e_all)
    (htyAll : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_all.subst Ξ.letSubst : T_all) :
    ∃ e_b, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (OpenTerm.close bev.priv (f_b.apps rb)) e_b ∧
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_all.subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T_all) := by
  revert harg f_s f_b hstart e_all T_all hrdAll htyAll
  induction hfa with
  | nil =>
    intro _ f_s f_b hstart e_all T_all hrdAll htyAll
    exact hstart hrdAll htyAll
  | @cons x y rs' rb' hxy htail ih =>
    intro harg f_s f_b hstart e_all T_all hrdAll htyAll
    refine ih (fun hx hrel => harg (List.mem_cons_of_mem _ hx) hrel) (f_s := .app f_s x) (f_b := .app f_b y) ?_ hrdAll htyAll
    intro e_fx Tfx hrdFx htyFx
    cases hrdFx with
    | app hrdF hrdX =>
      rename_i ef ex
      obtain ⟨Af, Bf, hfTy, hxTy, hteq⟩ := Defeq.app_inv htyFx
      obtain ⟨ef', hrf', hfeq⟩ := hstart hrdF hfTy
      obtain ⟨ex', hrx', hxeq⟩ := harg (List.mem_cons_self ..) hxy hrdX hxTy
      exact ⟨.app ef' ex', .app hrf' hrx', hteq.symm.conv (app_typed_congr hfeq hxeq)⟩

private theorem partialRepl_reads_exists_aux {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ (k : Nat) {s b_t : OpenTerm}
      {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
      {φ : Nat → Option (Var n)}
      {e_s : Expr (defAuxSigs P b syn) syn.universes.length n}
      {T : Expr (defAuxSigs P b syn) syn.universes.length m},
      sizeOf s ≤ k →
      PartialRepl syn.P (syn.universes.map .param) syn.registry s b_t →
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok) →
      ∀ (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m),
      (∀ q : Fin bev.fe.np,
        φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
          some ⟨q.val, by omega⟩) →
      (∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩) →
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
        (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs) →
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (s.close bev.priv) e_s →
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_s.subst Ξ.letSubst : T) →
      ∃ e_b, Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (b_t.close bev.priv) e_b ∧
        ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_s.subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T) := by
  intro k
  induction k with
  | zero =>
    intro s _ _ _ _ _ _ _ hsz
    cases s <;> simp_all
  | succ k ih =>
    intro s b_t n m Ξ φ e_s T hsz hpr hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrd hty
    have hE : EnvWF (defAuxEnv P b syn bev) := defAuxEnv_envWF hlay
    cases hpr with
    | bound | free | sort | const | natLit | strLit =>
      exact ⟨e_s, hrd, hty⟩
    | app hf ha =>
      rw [OpenTermH.app.sizeOf_spec] at hsz
      cases hrd with
      | app hrdF hrdA =>
        rename_i ef ea
        obtain ⟨Af, Bf, hfTy, haTy, hteq⟩ := Defeq.app_inv hty
        obtain ⟨ef', hrf', hfeq⟩ :=
          ih (by omega) hf hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdF hfTy
        obtain ⟨ea', hra', haeq⟩ :=
          ih (by omega) ha hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdA haTy
        exact ⟨.app ef' ea', .app hrf' hra', hteq.symm.conv (app_typed_congr hfeq haeq)⟩
    | lam ht hb =>
      rw [OpenTermH.lam.sizeOf_spec] at hsz
      cases hrd with
      | lam hrdT hrdB =>
        rename_i et eb
        obtain ⟨rt, hbTy, hteq⟩ := Defeq.lam_inv hty hΓ
        obtain ⟨uPi, hpiTy⟩ := hteq.right
        obtain ⟨⟨uT, htTy⟩, ⟨uR, hrTy⟩⟩ := Defeq.forallE_inv hpiTy
        obtain ⟨et', hrt', hteq'⟩ :=
          ih (by omega) ht hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdT htTy
        have hΓ₁ : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ ok := hΓ.snoc ⟨uT, htTy⟩
        obtain ⟨hP_map', hparamVar', hparamWF'⟩ := partialRepl_snocVar_invs hlay et hnp_n hnp_m hP_map hparamVar hparamWF
        obtain ⟨eb', hrb₁', hbeq⟩ :=
          ih (by omega) hb hΓ₁ (by omega) (by omega) hP_map' hparamVar' hparamWF' hrdB hbTy
        exact partialRepl_reads_lam_finish hE hΓ htTy hrTy hteq hrt' hteq' hrb₁' hbeq
    | pi ht hb =>
      rw [OpenTermH.pi.sizeOf_spec] at hsz
      cases hrd with
      | pi hrdT hrdB =>
        rename_i et eb
        obtain ⟨⟨uT, htTy⟩, ⟨uB, hbTy⟩⟩ := Defeq.forallE_inv hty
        obtain ⟨et', hrt', hteq'⟩ :=
          ih (by omega) ht hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdT htTy
        have hΓ₁ : (defAuxEnv P b syn bev)[(Ξ.snocVar et).toCtx] ⊢ ok := hΓ.snoc ⟨uT, htTy⟩
        obtain ⟨hP_map', hparamVar', hparamWF'⟩ := partialRepl_snocVar_invs hlay et hnp_n hnp_m hP_map hparamVar hparamWF
        obtain ⟨eb', hrb₁', hbeq⟩ :=
          ih (by omega) hb hΓ₁ (by omega) (by omega) hP_map' hparamVar' hparamWF' hrdB hbTy
        exact partialRepl_reads_pi_finish hE hΓ hty htTy hrt' hteq' hrb₁' hbeq
    | letE ht hv hb =>
      rw [OpenTermH.letE.sizeOf_spec] at hsz
      cases hrd with
      | letE hrdT hrdV hrdB =>
        rename_i et ev eb
        obtain ⟨rt, ⟨uT, htTy⟩, hvTy, hbInst, hteq⟩ := Defeq.letE_inv hty hΓ
        obtain ⟨et', hrt', hteq'⟩ :=
          ih (by omega) ht hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdT htTy
        obtain ⟨ev', hrv', hveq⟩ :=
          ih (by omega) hv hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdV hvTy
        have hbTy : (defAuxEnv P b syn bev)[(Ξ.snocLet et ev).toCtx] ⊢
            eb.subst (Ξ.snocLet et ev).letSubst : rt := by
          simpa only [LocalContext.toCtx, LocalContext.letSubst, ← Expr.inst_subst_lift] using hbInst
        have hP_map' : ∀ q : Fin bev.fe.np,
            liftFree φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
              some ⟨q.val, by omega⟩ := fun q => by
          simp [liftFree, hP_map q]
        have hparamVar' : ∀ q : Fin bev.fe.np, (Ξ.snocLet et ev).letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := fun q => by
          have hlt : q.val < n := by omega
          change Subst.extend Ξ.letSubst _ (Fin.castSucc ⟨q.val, hlt⟩) = _
          rw [Subst.extend_castSucc, hparamVar q]
        obtain ⟨eb', hrb₁', hbeq⟩ :=
          ih (Ξ := Ξ.snocLet et ev) (by omega) hb hΓ (by omega) hnp_m hP_map' hparamVar' hparamWF hrdB hbTy
        exact partialRepl_reads_letE_finish hE hΓ htTy hvTy hbInst hteq hrt' hteq' hrv' hveq hrb₁' hbeq
    | proj hs =>
      rw [OpenTermH.proj.sizeOf_spec] at hsz
      cases hrd with
      | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls vp ps_raw fieldIdx dec
          hco hdec huniq hlt hfi hrdS hsty hok hgp =>
        rw [canonicalProjTerm_subst] at hty
        obtain ⟨s'', hrs'', hseq⟩ :=
          ih (by omega) hs hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdS hsty
        refine ⟨canonicalProjTerm (defAuxEnv P b syn bev) η _ sSort c hi ls vp ps_raw fieldIdx s'',
          .proj hco hdec huniq hlt hfi hrs'' hseq.right hok hgp, ?_⟩
        rw [canonicalProjTerm_subst, canonicalProjTerm_subst]
        exact canonicalProjTerm_defeq_subject hE hΓ hseq hty
    | @hit a rest_s rest_b hrest =>
      have happs_append : ∀ (f : OpenTerm) (xs ys : List OpenTerm), f.apps (xs ++ ys) = (f.apps xs).apps ys := by
        intro f xs ys; unfold OpenTermH.apps; rw [List.foldl_append]
      rw [happs_append] at hrd
      rw [happs_append]
      exact partialRepl_reads_fold hrest
        (fun {x _} hx hxy {_ _} hrdX hxTy =>
          ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (sizeOf_lt_apps _ (List.mem_append_right _ hx)) hsz)) hxy hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrdX hxTy)
        (fun hrd0 hty0 => ⟨_, partialRepl_hit_head_defeq hlay a hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrd0 hty0⟩)
              hrd hty

theorem PartialRepl.reads_exists {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {s b_out : OpenTerm} (hpr : PartialRepl syn.P (syn.universes.map .param) syn.registry s b_out)
    {n m : Nat} {Ξ : LocalContext (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {e_s : Expr (defAuxSigs P b syn) syn.universes.length n}
    {T : Expr (defAuxSigs P b syn) syn.universes.length m}
    (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hP_map : ∀ q : Fin bev.fe.np,
      φ (syn.P[q.val]'(by have := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := bev.np_eq; omega)).1 =
        some ⟨q.val, by omega⟩)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (hrd : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (s.close bev.priv) e_s)
    (hty : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_s.subst Ξ.letSubst : T) :
    ∃ e_b : Expr (defAuxSigs P b syn) syn.universes.length n,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (b_out.close bev.priv) e_b ∧
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_s.subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T) :=
  partialRepl_reads_exists_aux hlay (sizeOf s) (Nat.le_refl _) hpr hΓ hnp_n hnp_m hP_map hparamVar hparamWF hrd hty


end ReadsExists

end Model

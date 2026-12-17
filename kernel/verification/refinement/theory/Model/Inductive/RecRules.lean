module

public import Model.Inductive.Exports
public import Model.Inductive.RecFinal
public import Model.Inductive.Provenance
public import SessionTheory.ListLemmas
meta import Model.ProofParts

/-!
# The role map and recursor rules of an installed block (milestone 1c §1.2, provenance.md §4)

`blockRoles_safe_shape` is the safe-step shape of co-signed Flag 2a-5 for the role map
`blockRoles` of a safe block.
-/

@[expose] public section

namespace Model

/-! ### The role map of a safe block -/

section RoleShape

open Metalean CategoryTheory Leap.EndStatement

theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp hk
      subst hka; subst h
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (list_lookup_mem h)

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

theorem mem_blockCoords_cases {n : Name}
    {rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))}
    (h : (n, rc) ∈ blockCoords P b syn bev) :
    (∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
      ∃ s : (blockSig P b syn bev).SortIdx, rc = .recr .here s := by
  dsimp only [blockCoords] at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn, Prod.mk.injEq] at h
  rcases h with ((⟨s, h1, _⟩ | ⟨s, _, c, h1, _⟩) | ⟨s, _, h2⟩) | haux
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt, Or.inl h1.symm⟩
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt,
      Or.inr ⟨(b.types[s]).ctors[c], List.getElem_mem c.isLt, h1.symm⟩⟩
  · exact Or.inr ⟨_, h2.symm⟩
  · cases h0 : b.types[0]? with
    | none => rw [h0] at haux; cases haux
    | some t0 =>
      rw [h0] at haux
      obtain ⟨a, _, h2⟩ := by simpa [List.mem_ofFn, Prod.mk.injEq] using haux
      exact Or.inr ⟨_, h2.symm⟩

/-- Everything `extendBlock_safe_shape` states about the successor's signature, role map and rows,
for the role map `blockRoles` of a safe block. -/
theorem blockRoles_safe_shape {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let ι := blockSig P b syn bev
    let ρ' := blockRoles P b syn bev
    Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
    ι.nparams = b.params ∧
    (∃ d, ρ'.indDecor Head.here = some d) ∧
    (∃ hs : b.types.length = ι.nsorts,
      ∀ i : Fin b.types.length,
        let t := b.types[i]
        let s : Fin ι.nsorts := i.cast hs
        ρ'.coord t.sig.name = some (.ind Head.here s) ∧
        ι.nindices s = t.indices ∧
        ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
        (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
          r.unsafeFlag = false ∧ r.partialFlag = false) ∧
        ∃ hc : t.ctors.length = ι.nctors s,
          ∀ j : Fin t.ctors.length,
            let c := t.ctors[j]
            ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
            ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
            ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
              r.unsafeFlag = false ∧ r.partialFlag = false) ∧
    (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
      ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
    (∀ n rc, ρ'.coord n = some rc →
      (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
      (n ∈ rs.map (·.name) ∧
        ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
         ∃ s : ι.SortIdx, rc = .recr Head.here s))) := by
  intro ι ρ'
  have hnames := blockRowNames_eq_rs_map hlay
  have hflags : ∀ r ∈ rs, r.unsafeFlag = false ∧ r.partialFlag = false := hlay.2.2.2.2.2.2.2.2.1
  have hformRs := hlay.2.2.2.2.2.2.2.2.2.2.1
  have hctorRs := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hprimF := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpubOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨blockRoles_extends P b syn bev, bev.np_eq, ⟨_, rfl⟩, ⟨rfl, fun i => ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl, fun j => ⟨?_, ?_, ?_⟩⟩
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · change bev.fe.nidx (Fin.castAdd syn.registry.length i) = (b.types[i]).indices
      rw [bev.dims_idx]
      exact (hprimF i).1
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    · obtain ⟨r, hr, hsig, _⟩ := hformRs i
      have hmem := List.mem_of_getElem? hr
      exact ⟨r, hmem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, hflags r hmem⟩
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨i, List.mem_finRange i, j, rfl⟩))
    · let ev := bev.ctor (Fin.castAdd syn.registry.length i) (j.cast (bev.dims_prim_ctors i))
      change ev.ordFields.length + ev.recFields.length = ((b.types[i]).ctors[j]).fields
      rw [ev.ordFields_add_recFields, ← bev.nf_eq i j, bev.dims_pub i j]
      exact ((hpubOpen i j).2.2.1).symm
    · have hic : (b.types[i], (b.types[i]).ctors[j]) ∈
          b.types.flatMap fun i => i.ctors.map (i, ·) := by
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨b.types[i], List.getElem_mem i.isLt, _, List.getElem_mem j.isLt, rfl⟩
      obtain ⟨r, hr, hsig, _⟩ := List.Forall₂.mem_left hctorRs hic
      have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      exact ⟨r, hmem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, hflags r hmem⟩
  · intro t₀ h0 a
    apply blockRoles_coord_of_mem P b syn bev hlay
    have h0' : b.types[0]? = some t₀ := by rw [← List.head?_eq_getElem?]; exact h0
    dsimp only [blockCoords]
    simp only [List.mem_append, h0', List.mem_ofFn]
    exact Or.inr ⟨a, rfl⟩
  · intro n rc hc
    cases hb : blockBind P b syn bev n with
    | none =>
      left
      simp only [ρ', blockRoles, Roles.snocInd, hb, Option.orElse] at hc
      obtain ⟨rc₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact ⟨rc₀, h₀, rfl⟩
    | some rc' =>
      have hc' : rc' = rc := by
        simp only [ρ', blockRoles, Roles.snocInd, hb, Option.orElse, Option.some.injEq] at hc
        exact hc
      subst hc'
      have hmem := list_lookup_mem hb
      right
      refine ⟨?_, mem_blockCoords_cases P b syn bev hmem⟩
      rw [hnames, ← blockCoords_map_fst P b syn bev]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩

end RoleShape

/-! ### The installed recursor row of a recursor coordinate -/

section RecursorRow

open Metalean CategoryTheory Leap.EndStatement

/-- The row at recursor position `j` of a safe block carries the recursor coordinate of member `j`. -/
theorem blockRoles_coord_recRow (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r) :
    (blockRoles P b syn bev).coord r.name =
      some (.recr .here (toSortIdx b.types.length syn.registry.length j)) := by
  have h0 : 0 < b.types.length := List.length_pos_of_ne_nil hlay.1
  have hn := congrArg (fun l => l[j.val]?) (blockLayoutPos_recNames hlay h0)
  simp only [List.getElem?_map, List.getElem?_drop, hr, Option.map_some] at hn
  by_cases hj : j.val < b.types.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn] at hn
    simp only [hj, ↓reduceDIte] at hn
    rw [Option.some.inj hn]
    have ht : toSortIdx b.types.length syn.registry.length j = .inl ⟨j.val, hj⟩ := by
      simp [toSortIdx, hj]
    rw [ht]
    exact blockRoles_coord_primRec P b syn bev hlay ⟨j.val, hj⟩
  · have ha : j.val - b.types.length < syn.registry.length := by
      have := j.isLt; dsimp [memberCountT] at this; omega
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_ofFn] at hn
    simp only [List.length_ofFn] at hn
    simp only [ha, ↓reduceDIte] at hn
    rw [Option.some.inj hn]
    have ht : toSortIdx b.types.length syn.registry.length j = .inr ⟨j.val - b.types.length, ha⟩ := by
      simp [toSortIdx, hj]
    rw [ht]
    exact blockRoles_coord_auxRec P b syn bev hlay h0 ⟨j.val - b.types.length, ha⟩

end RecursorRow

/-! ### Rule skeletons: abstraction, `toTerm?`, `peelLams`/`appSpine`, and `LvlMapEq` -/

section RuleSkeleton

variable {Hd : Type}

theorem OpenTermH.abstractRev_app (xs : List Nat) (d : Nat) (f a : OpenTermH Hd) :
    (OpenTermH.app f a).abstractRev xs d = .app (f.abstractRev xs d) (a.abstractRev xs d) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [OpenTermH.abstractRev, ih d, OpenTermH.abstractAt_app]

theorem OpenTermH.abstractRev_apps (xs : List Nat) (d : Nat) :
    ∀ (ys : List (OpenTermH Hd)) (f : OpenTermH Hd),
      (f.apps ys).abstractRev xs d = (f.abstractRev xs d).apps (ys.map (·.abstractRev xs d))
  | [], _ => rfl
  | y :: ys, f => by
    change ((OpenTermH.app f y).apps ys).abstractRev xs d = _
    rw [OpenTermH.abstractRev_apps xs d ys (.app f y), OpenTermH.abstractRev_app]
    rfl

theorem OpenTermH.abstractRev_bound (xs : List Nat) (d k : Nat) :
    (OpenTermH.bound (Hd := Hd) k).abstractRev xs d = .bound k := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [OpenTermH.abstractRev, ih d]; rfl

theorem OpenTermH.abstractRev_const (xs : List Nat) (d : Nat) (h : Hd) (us : List ULevel) :
    (OpenTermH.const h us).abstractRev xs d = .const h us := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [OpenTermH.abstractRev, ih d]; rfl

theorem OpenTermH.abstractAt_free (x d j : Nat) :
    (OpenTermH.free (Hd := Hd) j).abstractAt x d = if j = x then .bound d else .free j := rfl

theorem OpenTermH.abstractRev_free_not_mem {xs : List Nat} (d : Nat) {j : Nat} (hj : j ∉ xs) :
    (OpenTermH.free (Hd := Hd) j).abstractRev xs d = .free j := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hj
    simp only [OpenTermH.abstractRev, ih d hj.2, OpenTermH.abstractAt_free, hj.1, ↓reduceIte]

theorem OpenTermH.abstractRev_free_getElem {xs : List Nat} (hnd : xs.Nodup) (d : Nat)
    (i : Nat) (hi : i < xs.length) :
    (OpenTermH.free (Hd := Hd) (xs[i]'hi)).abstractRev xs d = .bound (d + (xs.length - 1 - i)) := by
  induction xs generalizing i d with
  | nil => cases hi
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, OpenTermH.abstractRev,
        OpenTermH.abstractRev_free_not_mem d hnd.1, OpenTermH.abstractAt_free, ↓reduceIte,
        List.length_cons]
      rfl
    | succ i =>
      have hi' : i < xs.length := by simp at hi; omega
      simp only [List.getElem_cons_succ, OpenTermH.abstractRev, ih hnd.2 d i hi']
      rw [show (x :: xs).length - 1 - (i + 1) = xs.length - 1 - i by simp; omega]
      rfl

/-- Peeling `k` leading lambdas commutes with `toTerm?`. -/
theorem peelLams_of_hasLeadBinders :
    ∀ (k : Nat) {t body : GenTerm} {t' : Term},
      OpenTermH.hasLeadBinders true k t body → t.toTerm? = some t' →
      ∃ doms body', peelLams k t' = some (doms, body') ∧ body.toTerm? = some body'
  | 0, t, body, t', h, ht => by
    cases h
    exact ⟨[], t', rfl, ht⟩
  | k + 1, t, body, t', h, ht => by
    obtain ⟨A, B, hAB, hB⟩ := h
    simp only [↓reduceIte] at hAB
    subst hAB
    simp only [GenTerm.toTerm?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨A', _, B', hB', rfl⟩ := ht
    obtain ⟨doms, body', hp, hb⟩ := peelLams_of_hasLeadBinders k hB hB'
    exact ⟨A' :: doms, body', by simp [peelLams, hp], hb⟩

theorem genTerm_toTerm?_apps_inv :
    ∀ (xs : List GenTerm) (f : GenTerm) {t : Term}, GenTerm.toTerm? (f.apps xs) = some t →
      ∃ f' xs', f.toTerm? = some f' ∧ xs.mapM GenTerm.toTerm? = some xs' ∧ t = xs'.foldl Term.app f'
  | [], f, t, h => ⟨t, [], h, rfl, rfl⟩
  | x :: xs, f, t, h => by
    obtain ⟨fx', xs', hfx, hxs, rfl⟩ := genTerm_toTerm?_apps_inv xs (.app f x) h
    simp only [GenTerm.toTerm?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hfx
    obtain ⟨f', hf, x', hx, rfl⟩ := hfx
    exact ⟨f', x' :: xs', hf, by simp [hx, hxs], rfl⟩

theorem Term.appSpine_foldl :
    ∀ (xs : List Term) (f : Term), Term.appSpine (xs.foldl Term.app f) =
      ((Term.appSpine f).1, (Term.appSpine f).2 ++ xs)
  | [], f => by simp
  | x :: xs, f => by
    rw [List.foldl_cons, Term.appSpine_foldl xs (.app f x)]
    simp [Term.appSpine]

theorem Term.appSpine_of_not_app {f : Term} (hf : ∀ g a, f ≠ .app g a) :
    Term.appSpine f = (f, []) := by
  cases f with
  | app g a => exact absurd rfl (hf g a)
  | _ => rfl

/-- The spine of the `toTerm?` image of an application. -/
theorem appSpine_of_toTerm?_apps {f : GenTerm} (xs : List GenTerm) {t : Term}
    (h : GenTerm.toTerm? (f.apps xs) = some t) :
    ∃ f' xs', f.toTerm? = some f' ∧ xs.mapM GenTerm.toTerm? = some xs' ∧
      Term.appSpine t = ((Term.appSpine f').1, (Term.appSpine f').2 ++ xs') := by
  obtain ⟨f', xs', hf', hxs, rfl⟩ := genTerm_toTerm?_apps_inv xs f h
  exact ⟨f', xs', hf', hxs, Term.appSpine_foldl xs' f'⟩

/-! #### Transport along `LvlMapEq` -/

theorem lvlMapEq_peelLams :
    ∀ (k : Nat) {t u : Term} {doms : List Term} {b : Term},
      OpenTermH.LvlMapEq t.toOpen u.toOpen → peelLams k t = some (doms, b) →
      ∃ doms' b', peelLams k u = some (doms', b') ∧ OpenTermH.LvlMapEq b.toOpen b'.toOpen
  | 0, t, u, doms, b, h, hp => by
    simp only [peelLams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨[], u, rfl, h⟩
  | k + 1, t, u, doms, b, h, hp => by
    cases t with
    | lam A B =>
      cases u with
      | lam A' B' =>
        cases h with
        | lam _ hB =>
          simp only [peelLams, Option.map_eq_some_iff] at hp
          obtain ⟨⟨doms₀, b₀⟩, hp₀, heq⟩ := hp
          simp only [Prod.mk.injEq] at heq
          obtain ⟨-, rfl⟩ := heq
          obtain ⟨doms', b', hp', hb'⟩ := lvlMapEq_peelLams k hB hp₀
          exact ⟨A' :: doms', b', by simp [peelLams, hp'], hb'⟩
      | _ => cases h
    | _ => simp [peelLams] at hp

theorem lvlMapEq_appSpine :
    ∀ {t u : Term}, OpenTermH.LvlMapEq t.toOpen u.toOpen →
      OpenTermH.LvlMapEq (Term.appSpine t).1.toOpen (Term.appSpine u).1.toOpen ∧
      List.Forall₂ (fun a a' : Term => OpenTermH.LvlMapEq a.toOpen a'.toOpen)
        (Term.appSpine t).2 (Term.appSpine u).2
  | .app f a, u, h => by
    cases u with
    | app f' a' =>
      cases h with
      | app hf ha =>
        obtain ⟨h1, h2⟩ := lvlMapEq_appSpine hf
        refine ⟨by simpa [Term.appSpine] using h1, ?_⟩
        simp only [Term.appSpine]
        exact List.rel_append h2 (List.Forall₂.cons ha List.Forall₂.nil)
    | _ => cases h
  | .bound _, u, h | .free _, u, h | .sort _, u, h | .const _ _, u, h | .lam _ _, u, h
  | .pi _ _, u, h | .letE _ _ _, u, h | .proj _ _ _, u, h | .natLit _, u, h | .strLit _, u, h => by
    cases u <;> first | exact ⟨h, .nil⟩ | cases h

theorem lvlMapEq_bound_inv {i : Nat} {u : Term}
    (h : OpenTermH.LvlMapEq (Term.bound i).toOpen u.toOpen) : u = .bound i := by
  cases u <;> cases h; rfl

theorem lvlMapEq_const_inv {n : Name} {ls : List ULevel} {u : Term}
    (h : OpenTermH.LvlMapEq (Term.const n ls).toOpen u.toOpen) : ∃ ls', u = .const n ls' := by
  cases u <;> cases h; exact ⟨_, rfl⟩

/-! #### `HasConst` along subterm positions -/

theorem Term.hasConst_of_peelLams :
    ∀ (k : Nat) {t : Term} {doms : List Term} {b : Term} {n : Name} {ls : List ULevel},
      peelLams k t = some (doms, b) → b.HasConst n ls → t.HasConst n ls
  | 0, t, doms, b, n, ls, hp, hb => by
    simp only [peelLams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hb
  | k + 1, .lam A B, doms, b, n, ls, hp, hb => by
    simp only [peelLams, Option.map_eq_some_iff] at hp
    obtain ⟨⟨doms₀, b₀⟩, hp₀, heq⟩ := hp
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    exact Or.inr (Term.hasConst_of_peelLams k hp₀ hb)
  | _ + 1, .bound _, _, _, _, _, hp, _ | _ + 1, .free _, _, _, _, _, hp, _
  | _ + 1, .sort _, _, _, _, _, hp, _ | _ + 1, .const _ _, _, _, _, _, hp, _
  | _ + 1, .app _ _, _, _, _, _, hp, _ | _ + 1, .pi _ _, _, _, _, _, hp, _
  | _ + 1, .letE _ _ _, _, _, _, _, hp, _ | _ + 1, .proj _ _ _, _, _, _, _, hp, _
  | _ + 1, .natLit _, _, _, _, _, hp, _ | _ + 1, .strLit _, _, _, _, _, hp, _ => by
    simp [peelLams] at hp

theorem Term.hasConst_of_appSpine_head :
    ∀ {t : Term} {n : Name} {ls : List ULevel},
      (Term.appSpine t).1.HasConst n ls → t.HasConst n ls
  | .app f a, n, ls, h => Or.inl (Term.hasConst_of_appSpine_head (by simpa [Term.appSpine] using h))
  | .bound _, _, _, h | .free _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h
  | .lam _ _, _, _, h | .pi _ _, _, _, h | .letE _ _ _, _, _, h | .proj _ _ _, _, _, h
  | .natLit _, _, _, h | .strLit _, _, _, h => h

theorem Term.hasConst_of_appSpine_arg :
    ∀ {t : Term} {a : Term} {n : Name} {ls : List ULevel},
      a ∈ (Term.appSpine t).2 → a.HasConst n ls → t.HasConst n ls
  | .app f x, a, n, ls, ha, h => by
    simp only [Term.appSpine, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact Or.inl (Term.hasConst_of_appSpine_arg ha h)
    · exact Or.inr h
  | .bound _, _, _, _, ha, _ | .free _, _, _, _, ha, _ | .sort _, _, _, _, ha, _
  | .const _ _, _, _, _, ha, _ | .lam _ _, _, _, _, ha, _ | .pi _ _, _, _, _, ha, _
  | .letE _ _ _, _, _, _, ha, _ | .proj _ _ _, _, _, _, ha, _ | .natLit _, _, _, _, ha, _
  | .strLit _, _, _, _, ha, _ => by simp [Term.appSpine] at ha

end RuleSkeleton

/-! ### D6 at the installing step -/

section D6Local

open Metalean CategoryTheory Leap.EndStatement

/-- `mapM` of a domain-restoring map keeps the binder ids. -/
theorem mapM_pair_fst {f : GenTerm → Option GenTerm} :
    ∀ {bs bs' : List (OpenBinderH GenHead)},
      bs.mapM (fun p => (f p.2).map (p.1, ·)) = some bs' → bs'.map Prod.fst = bs.map Prod.fst
  | [], bs', h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: xs, bs', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨y, ⟨t, _, rfl⟩, ys, hys, rfl⟩ := h
    simp [mapM_pair_fst hys]

/-- Restoring a `bindRaw true` telescope restores the domains and the body under the same ids. -/
theorem restoreExprT_bindRaw_lam (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (htpl : ∀ hd t, template hd = some t → t.ClosedAt 0 ∧ ∀ y, t.freeIn y = true → y ∈ P.map Prod.fst) :
    ∀ (bs : List (OpenBinderH GenHead)) (X : GenTerm) {Y : GenTerm},
      restoreExprT P template recName (OpenTermH.bindRaw true bs X) = some Y →
      ∃ bs' X', Y = OpenTermH.bindRaw true bs' X' ∧ bs'.map Prod.fst = bs.map Prod.fst ∧
        restoreExprT P template recName X = some X'
  | [], X, Y, h => ⟨[], Y, rfl, rfl, h⟩
  | (x, A) :: bs, X, Y, h => by
    change restoreExprT P template recName
      (.lam A ((OpenTermH.bindRaw true bs X).abstractAt x 0)) = some Y at h
    rw [restoreExprT_lam] at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A', hA', B', hB', rfl⟩ := h
    rw [restoreExprT_abstractAt P template recName htpl _ _ (Nat.le_refl _) x 0,
      Option.map_eq_some_iff] at hB'
    obtain ⟨B₀, hB₀, rfl⟩ := hB'
    obtain ⟨bs', X', rfl, hids, hX'⟩ := restoreExprT_bindRaw_lam P template recName htpl bs X hB₀
    exact ⟨(x, A') :: bs', X', rfl, by simp [hids], hX'⟩

theorem OpenTermH.spine_apps_const (n : GenHead) (us : List ULevel) (xs : List GenTerm) :
    ((OpenTermH.const n us).apps xs).spine = (.const n us, xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    simp only [OpenTermH.apps, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    simp [OpenTermH.spine, ih]

/-- Restoring an application of a recursor constant renames the head and restores the arguments. -/
theorem restoreExprT_apps_recConst (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {n : GenHead} (htn : template n = none) (us : List ULevel) (xs : List GenTerm) {Y : GenTerm}
    (h : restoreExprT P template recName ((OpenTermH.const n us).apps xs) = some Y) :
    ∃ xs', xs.mapM (restoreExprT P template recName) = some xs' ∧
      Y = (OpenTermH.const ((recName n).getD n) us).apps xs' := by
  cases hr : recName n with
  | some n' =>
    have hsp := OpenTermH.spine_apps_const n us xs
    rw [restoreExprT_const_spine P template recName hsp, hr] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨xs', hxs', rfl⟩ := h
    exact ⟨xs', hxs', rfl⟩
  | none =>
    rw [restoreExprT_apps_of_head P template recName (hd := .const n us) rfl
      (fun n₁ us₁ he => by cases he; exact ⟨hr, htn⟩)
      (by rw [restoreExprT] <;> simp [OpenTermH.spine, hr, htn]) xs,
      Option.map_eq_some_iff] at h
    obtain ⟨xs', hxs', rfl⟩ := h
    exact ⟨xs', hxs', rfl⟩

private theorem openBindersT_levelsIn {ps : List Name} :
    ∀ {e : GenTerm} {vs : List GenTerm} {body : GenTerm},
      openBindersT e vs = some body → e.LevelsIn ps →
      (∀ v ∈ vs, v.LevelsIn ps) → body.LevelsIn ps
  | _, [], _, h, he, _ => by cases Option.some.inj h; exact he
  | .pi _ b, v :: vs, body, h, he, hvs => by
    simp only [openBindersT] at h
    exact openBindersT_levelsIn h
      (OpenTermH.levelsIn_substOne (hvs v List.mem_cons_self) 0 he.2)
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
  | .lam _ b, v :: vs, body, h, he, hvs => by
    simp only [openBindersT] at h
    exact openBindersT_levelsIn h
      (OpenTermH.levelsIn_substOne (hvs v List.mem_cons_self) 0 he.2)
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
  | .bound _, _ :: _, _, h, _, _ | .free _, _ :: _, _, h, _, _
  | .sort _, _ :: _, _, h, _, _ | .const _ _, _ :: _, _, h, _, _
  | .app _ _, _ :: _, _, h, _, _ | .letE _ _ _, _ :: _, _, h, _, _
  | .proj _ _ _, _ :: _, _, h, _, _ | .natLit _, _ :: _, _, h, _, _
  | .strLit _, _ :: _, _, h, _, _ => by simp [openBindersT] at h

private theorem instLamsT_levelsIn {ps : List Name} :
    ∀ {t : GenTerm} {vs : List GenTerm} {out : GenTerm},
      instLamsT t vs = some out → t.LevelsIn ps →
      (∀ v ∈ vs, v.LevelsIn ps) → out.LevelsIn ps
  | _, [], _, h, ht, _ => by cases Option.some.inj h; exact ht
  | .lam _ b, v :: vs, out, h, ht, hvs => by
    simp only [instLamsT] at h
    exact instLamsT_levelsIn h
      (OpenTermH.levelsIn_substOne (hvs v List.mem_cons_self) 0 ht.2)
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
  | .bound _, _ :: _, _, h, _, _ | .free _, _ :: _, _, h, _, _
  | .sort _, _ :: _, _, h, _, _ | .const _ _, _ :: _, _, h, _, _
  | .app _ _, _ :: _, _, h, _, _ | .pi _ _, _ :: _, _, h, _, _
  | .letE _ _ _, _ :: _, _, h, _, _ | .proj _ _ _, _ :: _, _, h, _, _
  | .natLit _, _ :: _, _, h, _, _ | .strLit _, _ :: _, _, h, _, _ => by
    simp [instLamsT] at h

private theorem restoreExprT_levelsIn (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {ps : List Name}
    (hP : ∀ p ∈ P, p.2.LevelsIn ps)
    (htpl : ∀ hd t, template hd = some t → t.LevelsIn ps) :
    ∀ {e e' : GenTerm}, restoreExprT P template recName e = some e' →
      e.LevelsIn ps → e'.LevelsIn ps := by
  suffices hgo : ∀ (k : Nat) {e e' : GenTerm}, e.treeSize ≤ k →
      restoreExprT P template recName e = some e' → e.LevelsIn ps → e'.LevelsIn ps from
    fun {e e'} h he => hgo e.treeSize (Nat.le_refl _) h he
  intro k
  induction k with
  | zero => intro e _ hle; cases e <;> simp [OpenTermH.treeSize] at hle
  | succ k ih =>
    intro e e' hle hrest he
    have ihLt : ∀ {a a' : GenTerm}, a.treeSize < e.treeSize →
        restoreExprT P template recName a = some a' → a.LevelsIn ps → a'.LevelsIn ps :=
      fun ha hr h => ih (by omega) hr h
    have hmapLv : ∀ {args rs : List GenTerm},
        (∀ a ∈ args, a.treeSize < e.treeSize) → (∀ a ∈ args, a.LevelsIn ps) →
        args.mapM (restoreExprT P template recName) = some rs →
        ∀ r ∈ rs, r.LevelsIn ps := by
      intro args; induction args with
      | nil => intro rs _ _ hm; cases hm; exact fun _ h => nomatch h
      | cons a rest ihr =>
        intro rs hlt haLv hm
        simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨ra, hra, rs', hrs', rfl⟩ := hm
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ihLt (hlt a List.mem_cons_self) hra (haLv a List.mem_cons_self)
        · exact ihr (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
            (fun y hy => haLv y (List.mem_cons_of_mem _ hy)) hrs' r hr'
    cases hsp : e.spine with
    | mk hd args =>
      cases hd with
      | const n us =>
        rw [restoreExprT_const_spine P template recName hsp] at hrest
        have ⟨hhdLv, hargsLv⟩ := OpenTermH.levelsIn_spine he
        rw [hsp] at hhdLv hargsLv
        have hlt : ∀ a ∈ args, a.treeSize < e.treeSize := fun a ha =>
          OpenTermH.treeSize_spine_lt e a (by rw [hsp]; exact ha)
        cases hrn : recName n with
        | some n' =>
          simp only [hrn, Option.map_eq_some_iff] at hrest
          obtain ⟨rs, hrs, rfl⟩ := hrest
          exact OpenTermH.levelsIn_apps_iff.mpr ⟨hhdLv, hmapLv hlt hargsLv hrs⟩
        | none =>
          cases htn : template n with
          | some t =>
            simp only [hrn, htn] at hrest
            split at hrest
            · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
              obtain ⟨rs, hrs, inst, hinst, rfl⟩ := hrest
              have hrsLv := hmapLv hlt hargsLv hrs
              have hinstLv : inst.LevelsIn ps :=
                instLamsT_levelsIn hinst
                  (OpenTermH.levelsIn_bindRaw hP (htpl n t htn))
                  (fun r hr => hrsLv r (List.mem_of_mem_take hr))
              exact OpenTermH.levelsIn_apps_iff.mpr
                ⟨hinstLv, fun r hr => hrsLv r (List.mem_of_mem_drop hr)⟩
            · cases hrest
          | none =>
            simp only [hrn, htn] at hrest
            cases e with
            | app f a =>
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
              obtain ⟨f', hf', a', ha', rfl⟩ := hrest
              exact ⟨ihLt (by simp only [OpenTermH.treeSize]; omega) hf' he.1,
                ihLt (by simp only [OpenTermH.treeSize]; omega) ha' he.2⟩
            | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _
            | proj _ _ _ | natLit _ | strLit _ =>
              cases Option.some.inj hrest; exact he
      | _ =>
        cases e with
        | app f a =>
          have hnc : ∀ n us, f.spine.1 = .const n us → recName n = none ∧ template n = none := by
            intro n us hf
            have : (OpenTermH.app f a).spine.1 = .const n us := by simp [OpenTermH.spine, hf]
            rw [hsp] at this; cases this
          rw [restoreExprT_app_nonconst P template recName hnc] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨f', hf', a', ha', rfl⟩ := hrest
          exact ⟨ihLt (by simp only [OpenTermH.treeSize]; omega) hf' he.1,
            ihLt (by simp only [OpenTermH.treeSize]; omega) ha' he.2⟩
        | lam A b =>
          rw [restoreExprT_lam] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨A', hA', b', hb', rfl⟩ := hrest
          exact ⟨ihLt (by simp only [OpenTermH.treeSize]; omega) hA' he.1,
            ihLt (by simp only [OpenTermH.treeSize]; omega) hb' he.2⟩
        | pi A b =>
          rw [restoreExprT_pi] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨A', hA', b', hb', rfl⟩ := hrest
          exact ⟨ihLt (by simp only [OpenTermH.treeSize]; omega) hA' he.1,
            ihLt (by simp only [OpenTermH.treeSize]; omega) hb' he.2⟩
        | letE A v b =>
          rw [restoreExprT_letE] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨A', hA', v', hv', b', hb', rfl⟩ := hrest
          exact ⟨ihLt (by simp only [OpenTermH.treeSize]; omega) hA' he.1,
            ihLt (by simp only [OpenTermH.treeSize]; omega) hv' he.2.1,
            ihLt (by simp only [OpenTermH.treeSize]; omega) hb' he.2.2⟩
        | proj o i s =>
          rw [restoreExprT_proj] at hrest
          simp only [Option.map_eq_some_iff] at hrest
          obtain ⟨s', hs', rfl⟩ := hrest
          exact ihLt (a := s) (a' := s') (by simp only [OpenTermH.treeSize]; omega) hs' he
        | bound _ => rw [restoreExprT_bound] at hrest; cases Option.some.inj hrest; exact he
        | free _ => rw [restoreExprT_free] at hrest; cases Option.some.inj hrest; exact he
        | sort _ => rw [restoreExprT_sort] at hrest; cases Option.some.inj hrest; exact he
        | natLit _ => rw [restoreExprT_natLit] at hrest; cases Option.some.inj hrest; exact he
        | strLit _ => rw [restoreExprT_strLit] at hrest; cases Option.some.inj hrest; exact he
        | const _ _ => simp [OpenTermH.spine] at hsp

/-- Restoration below parameter binders preserves `OpenTermH.LevelsIn ps`. -/
theorem restoreBindersT_levelsIn (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {ps : List Name}
    (hP : ∀ p ∈ P, p.2.LevelsIn ps)
    (htpl : ∀ hd t, template hd = some t → t.LevelsIn ps)
    {e e' : GenTerm} (h : restoreBindersT P template recName e = some e')
    (he : e.LevelsIn ps) : e'.LevelsIn ps := by
  unfold restoreBindersT at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨body, hopen, body', hrest, rfl⟩ := h
  have hvars : ∀ v ∈ OpenTermH.vars P, v.LevelsIn ps := by
    intro v hv
    simp only [OpenTermH.vars, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    trivial
  exact OpenTermH.levelsIn_bindRaw hP
    (restoreExprT_levelsIn P template recName hP htpl hrest (openBindersT_levelsIn hopen he hvars))

private theorem genTerm_hasConst_mapVars {h : GenHead} {ls : List ULevel}
    {fb ff : Nat → Nat → GenTerm} :
    ∀ {t : GenTerm} (d : Nat), GenTerm.HasConst h ls (t.mapVars fb ff d) →
      GenTerm.HasConst h ls t ∨ (∃ d' i, GenTerm.HasConst h ls (fb d' i)) ∨
        (∃ d' x, GenTerm.HasConst h ls (ff d' x))
  | .bound i, d, hc => Or.inr (Or.inl ⟨d, i, hc⟩)
  | .free x, d, hc => Or.inr (Or.inr ⟨d, x, hc⟩)
  | .sort _, _, hc | .natLit _, _, hc | .strLit _, _, hc => False.elim hc
  | .const _ _, _, hc => Or.inl hc
  | .app f a, d, hc =>
    hc.elim
      (fun h1 => (genTerm_hasConst_mapVars (t := f) d h1).elim (Or.inl ∘ Or.inl) Or.inr)
      (fun h2 => (genTerm_hasConst_mapVars (t := a) d h2).elim (Or.inl ∘ Or.inr) Or.inr)
  | .lam t b, d, hc | .pi t b, d, hc =>
    hc.elim
      (fun h1 => (genTerm_hasConst_mapVars (t := t) d h1).elim (Or.inl ∘ Or.inl) Or.inr)
      (fun h2 => (genTerm_hasConst_mapVars (t := b) (d + 1) h2).elim (Or.inl ∘ Or.inr) Or.inr)
  | .letE t v b, d, hc =>
    hc.elim
      (fun h1 => (genTerm_hasConst_mapVars (t := t) d h1).elim (Or.inl ∘ Or.inl) Or.inr)
      (fun h23 => h23.elim
        (fun h2 => (genTerm_hasConst_mapVars (t := v) d h2).elim (Or.inl ∘ Or.inr ∘ Or.inl) Or.inr)
        (fun h3 => (genTerm_hasConst_mapVars (t := b) (d + 1) h3).elim (Or.inl ∘ Or.inr ∘ Or.inr) Or.inr))
  | .proj _ _ s, d, hc => genTerm_hasConst_mapVars (t := s) d hc

private theorem genTerm_hasConst_shift {h : GenHead} {ls : List ULevel}
    {t : GenTerm} {k : Nat} (hc : GenTerm.HasConst h ls (t.shift k)) : GenTerm.HasConst h ls t := by
  unfold OpenTermH.shift at hc
  rcases genTerm_hasConst_mapVars (t := t) 0 hc with ht | ⟨_, _, hb⟩ | ⟨_, _, hf⟩
  · exact ht
  · exact False.elim hb
  · exact False.elim hf

private theorem genTerm_hasConst_substOne {h : GenHead} {ls : List ULevel}
    {t v : GenTerm} {d : Nat} (hc : GenTerm.HasConst h ls (t.substOne v d)) :
    GenTerm.HasConst h ls t ∨ GenTerm.HasConst h ls v := by
  unfold OpenTermH.substOne at hc
  rcases genTerm_hasConst_mapVars (t := t) d hc with ht | ⟨d', i, hb⟩ | ⟨_, _, hf⟩
  · exact Or.inl ht
  · by_cases h1 : i < d'
    · simp [h1, GenTerm.HasConst] at hb
    · by_cases h2 : i = d'
      · simp [h2] at hb; exact Or.inr (genTerm_hasConst_shift hb)
      · simp [h1, h2, GenTerm.HasConst] at hb
  · exact False.elim hf

private theorem genTerm_hasConst_abstractOne {h : GenHead} {ls : List ULevel}
    {x : Nat} {t : GenTerm} (hc : GenTerm.HasConst h ls (t.abstractOne x)) : GenTerm.HasConst h ls t := by
  unfold OpenTermH.abstractOne at hc
  rcases genTerm_hasConst_mapVars (t := t) 0 hc with ht | ⟨_, _, hb⟩ | ⟨_, _, hf⟩
  · exact ht
  · exact False.elim hb
  · split at hf <;> exact False.elim hf

/-- Opening bound variables introduces no new constant occurrences. -/
theorem GenTerm.hasConst_openAt {h : GenHead} {ls : List ULevel}
    {xs : List Nat} {t : GenTerm} (hc : GenTerm.HasConst h ls (t.openAt xs)) : GenTerm.HasConst h ls t := by
  unfold OpenTermH.openAt at hc
  rcases genTerm_hasConst_mapVars (t := t) 0 hc with ht | ⟨_, _, hb⟩ | ⟨_, _, hf⟩
  · exact ht
  · split at hb <;> exact False.elim hb
  · exact False.elim hf

/-- A constant occurs in `f.apps xs` iff it occurs in `f` or in some argument in `xs`. -/
theorem GenTerm.hasConst_apps_iff {h : GenHead} {ls : List ULevel} :
    ∀ {f : GenTerm} {xs : List GenTerm},
      GenTerm.HasConst h ls (f.apps xs) ↔ GenTerm.HasConst h ls f ∨ ∃ x ∈ xs, GenTerm.HasConst h ls x
  | _, [] => by simp [OpenTermH.apps]
  | f, x :: xs => by
    constructor
    · intro hc
      rcases (GenTerm.hasConst_apps_iff (f := .app f x) (xs := xs)).mp hc with hfx | ⟨y, hy, hyc⟩
      · exact hfx.elim Or.inl (fun hx => Or.inr ⟨x, List.mem_cons_self .., hx⟩)
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyc⟩
    · intro hc
      apply (GenTerm.hasConst_apps_iff (f := .app f x) (xs := xs)).mpr
      rcases hc with hf | ⟨y, hy, hyc⟩
      · exact Or.inl (Or.inl hf)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl (Or.inr hyc)
        · exact Or.inr ⟨y, hy', hyc⟩

private theorem GenTerm.hasConst_of_spine_head {h : GenHead} {ls : List ULevel} :
    ∀ {e : GenTerm}, GenTerm.HasConst h ls e.spine.1 → GenTerm.HasConst h ls e
  | .app f _, hc => Or.inl (GenTerm.hasConst_of_spine_head (e := f) (by simpa [OpenTermH.spine] using hc))
  | .bound _, hc | .free _, hc | .sort _, hc | .const _ _, hc | .lam _ _, hc | .pi _ _, hc
  | .letE _ _ _, hc | .proj _ _ _, hc | .natLit _, hc | .strLit _, hc => hc

private theorem GenTerm.hasConst_of_spine_arg {h : GenHead} {ls : List ULevel} :
    ∀ {e a : GenTerm}, a ∈ e.spine.2 → GenTerm.HasConst h ls a → GenTerm.HasConst h ls e
  | .app f x, a, ha, hc => by
    simp only [OpenTermH.spine, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha' | rfl
    · exact Or.inl (GenTerm.hasConst_of_spine_arg ha' hc)
    · exact Or.inr hc
  | .bound _, _, ha, _ | .free _, _, ha, _ | .sort _, _, ha, _ | .const _ _, _, ha, _
  | .lam _ _, _, ha, _ | .pi _ _, _, ha, _ | .letE _ _ _, _, ha, _ | .proj _ _ _, _, ha, _
  | .natLit _, _, ha, _ | .strLit _, _, ha, _ => by simp [OpenTermH.spine] at ha

private theorem genTerm_hasConst_bindRaw {h : GenHead} {ls : List ULevel} {isLam : Bool} :
    ∀ {bs : List (OpenBinderH GenHead)} {body : GenTerm},
      GenTerm.HasConst h ls (OpenTermH.bindRaw isLam bs body) →
      (∃ b ∈ bs, GenTerm.HasConst h ls b.2) ∨ GenTerm.HasConst h ls body
  | [], _, hc => Or.inr hc
  | b :: bs, body, hc => by
    have hstep : GenTerm.HasConst h ls b.2 ∨
        GenTerm.HasConst h ls ((OpenTermH.bindRaw isLam bs body).abstractOne b.1) := by
      cases isLam <;> exact hc
    rcases hstep with hb | hrest
    · exact Or.inl ⟨b, List.mem_cons_self .., hb⟩
    · rcases genTerm_hasConst_bindRaw (isLam := isLam) (genTerm_hasConst_abstractOne hrest) with
        ⟨b', hb', hbc⟩ | hbody
      · exact Or.inl ⟨b', List.mem_cons_of_mem _ hb', hbc⟩
      · exact Or.inr hbody

private theorem genTerm_hasConst_openBindersT {h : GenHead} {ls : List ULevel} :
    ∀ {e : GenTerm} {vs : List GenTerm} {body : GenTerm},
      openBindersT e vs = some body →
      (∀ v ∈ vs, ¬ GenTerm.HasConst h ls v) →
      GenTerm.HasConst h ls body → GenTerm.HasConst h ls e
  | _, [], _, hop, _, hc => by cases Option.some.inj hop; exact hc
  | .pi _ b, v :: vs, body, hop, hvs, hc => by
    simp only [openBindersT] at hop
    have hsub := genTerm_hasConst_openBindersT hop (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) hc
    rcases genTerm_hasConst_substOne hsub with hb | hv
    · exact Or.inr hb
    · exact False.elim (hvs v List.mem_cons_self hv)
  | .lam _ b, v :: vs, body, hop, hvs, hc => by
    simp only [openBindersT] at hop
    have hsub := genTerm_hasConst_openBindersT hop (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) hc
    rcases genTerm_hasConst_substOne hsub with hb | hv
    · exact Or.inr hb
    · exact False.elim (hvs v List.mem_cons_self hv)
  | .bound _, _ :: _, _, hop, _, _ | .free _, _ :: _, _, hop, _, _
  | .sort _, _ :: _, _, hop, _, _ | .const _ _, _ :: _, _, hop, _, _
  | .app _ _, _ :: _, _, hop, _, _ | .letE _ _ _, _ :: _, _, hop, _, _
  | .proj _ _ _, _ :: _, _, hop, _, _ | .natLit _, _ :: _, _, hop, _, _
  | .strLit _, _ :: _, _, hop, _, _ => by simp [openBindersT] at hop

private theorem genTerm_hasConst_instLamsT {h : GenHead} {ls : List ULevel} :
    ∀ {t : GenTerm} {vs : List GenTerm} {out : GenTerm},
      instLamsT t vs = some out → GenTerm.HasConst h ls out →
      GenTerm.HasConst h ls t ∨ ∃ v ∈ vs, GenTerm.HasConst h ls v
  | _, [], _, hi, hc => by cases Option.some.inj hi; exact Or.inl hc
  | .lam _ b, v :: vs, out, hi, hc => by
    simp only [instLamsT] at hi
    rcases genTerm_hasConst_instLamsT hi hc with hsub | ⟨u, hu, huc⟩
    · rcases genTerm_hasConst_substOne hsub with hb | hv
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨v, List.mem_cons_self .., hv⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, huc⟩
  | .bound _, _ :: _, _, hi, _ | .free _, _ :: _, _, hi, _
  | .sort _, _ :: _, _, hi, _ | .const _ _, _ :: _, _, hi, _
  | .app _ _, _ :: _, _, hi, _ | .pi _ _, _ :: _, _, hi, _
  | .letE _ _ _, _ :: _, _, hi, _ | .proj _ _ _, _ :: _, _, hi, _
  | .natLit _, _ :: _, _, hi, _ | .strLit _, _ :: _, _, hi, _ => by simp [instLamsT] at hi

private theorem restoreExprT_hasConst (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {h : GenHead} {ls : List ULevel}
    (hP : ∀ p ∈ P, ¬ GenTerm.HasConst h ls p.2)
    (htpl : ∀ hd t, template hd = some t → ¬ GenTerm.HasConst h ls t) :
    ∀ {e e' : GenTerm}, restoreExprT P template recName e = some e' →
      GenTerm.HasConst h ls e' →
      GenTerm.HasConst h ls e ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls e := by
  suffices hgo : ∀ (k : Nat) {e e' : GenTerm}, e.treeSize ≤ k →
      restoreExprT P template recName e = some e' → GenTerm.HasConst h ls e' →
      GenTerm.HasConst h ls e ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls e from
    fun {e e'} hr hc => hgo e.treeSize (Nat.le_refl _) hr hc
  intro k
  induction k with
  | zero => intro e _ hle; cases e <;> simp [OpenTermH.treeSize] at hle
  | succ k ih =>
    intro e e' hle hrest hc
    have ihLt : ∀ {a a' : GenTerm}, a.treeSize < e.treeSize →
        restoreExprT P template recName a = some a' → GenTerm.HasConst h ls a' →
        GenTerm.HasConst h ls a ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls a :=
      fun ha hr h' => ih (by omega) hr h'
    have hmapHC : ∀ {args rs : List GenTerm},
        (∀ a ∈ args, a.treeSize < e.treeSize) →
        args.mapM (restoreExprT P template recName) = some rs →
        ∀ r ∈ rs, GenTerm.HasConst h ls r →
        ∃ a ∈ args, GenTerm.HasConst h ls a ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls a := by
      intro args; induction args with
      | nil => intro rs _ hm _ hr; cases hm; cases hr
      | cons a rest ihr =>
        intro rs hlt hm r hr hrc
        simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
        obtain ⟨ra, hra, rs', hrs', rfl⟩ := hm
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨a, List.mem_cons_self .., ihLt (hlt a List.mem_cons_self) hra hrc⟩
        · obtain ⟨b, hb, hbc⟩ := ihr (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) hrs' r hr' hrc
          exact ⟨b, List.mem_cons_of_mem _ hb, hbc⟩
    cases hsp : e.spine with
    | mk hd args =>
      cases hd with
      | const n us =>
        rw [restoreExprT_const_spine P template recName hsp] at hrest
        have hlt : ∀ a ∈ args, a.treeSize < e.treeSize := fun a ha =>
          OpenTermH.treeSize_spine_lt e a (by rw [hsp]; exact ha)
        have hliftArg : ∀ {a : GenTerm}, a ∈ args →
            (GenTerm.HasConst h ls a ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls a) →
            GenTerm.HasConst h ls e ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls e := by
          intro a ha hor
          have ha' : a ∈ e.spine.2 := by rw [hsp]; exact ha
          exact hor.imp (GenTerm.hasConst_of_spine_arg ha')
            (fun ⟨h₀, hr0, ha0⟩ => ⟨h₀, hr0, GenTerm.hasConst_of_spine_arg ha' ha0⟩)
        cases hrn : recName n with
        | some n' =>
          simp only [hrn, Option.map_eq_some_iff] at hrest
          obtain ⟨rs, hrs, rfl⟩ := hrest
          rcases GenTerm.hasConst_apps_iff.mp hc with hhd | ⟨r, hr, hrc⟩
          · obtain ⟨rfl, rfl⟩ := hhd
            refine Or.inr ⟨n, hrn, GenTerm.hasConst_of_spine_head ?_⟩
            rw [hsp]; exact ⟨rfl, rfl⟩
          · obtain ⟨a, ha, hac⟩ := hmapHC hlt hrs r hr hrc
            exact hliftArg ha hac
        | none =>
          cases htn : template n with
          | some t =>
            simp only [hrn, htn] at hrest
            split at hrest
            · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
              obtain ⟨rs, hrs, inst, hinst, rfl⟩ := hrest
              rcases GenTerm.hasConst_apps_iff.mp hc with hinstC | ⟨r, hr, hrc⟩
              · rcases genTerm_hasConst_instLamsT hinst hinstC with hbindC | ⟨r, hr, hrc⟩
                · rcases genTerm_hasConst_bindRaw hbindC with ⟨p, hp, hpc⟩ | htC
                  · exact False.elim (hP p hp hpc)
                  · exact False.elim (htpl n t htn htC)
                · obtain ⟨a, ha, hac⟩ := hmapHC hlt hrs r (List.mem_of_mem_take hr) hrc
                  exact hliftArg ha hac
              · obtain ⟨a, ha, hac⟩ := hmapHC hlt hrs r (List.mem_of_mem_drop hr) hrc
                exact hliftArg ha hac
            · cases hrest
          | none =>
            simp only [hrn, htn] at hrest
            cases e with
            | app f a =>
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
              obtain ⟨f', hf', a', ha', rfl⟩ := hrest
              rcases hc with hfc | hac
              · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hf' hfc).imp
                  Or.inl (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inl h0⟩)
              · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) ha' hac).imp
                  Or.inr (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inr h0⟩)
            | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _
            | proj _ _ _ | natLit _ | strLit _ =>
              cases Option.some.inj hrest; exact Or.inl hc
      | _ =>
        cases e with
        | app f a =>
          have hnc : ∀ n us, f.spine.1 = .const n us → recName n = none ∧ template n = none := by
            intro n us hf
            have : (OpenTermH.app f a).spine.1 = .const n us := by simp [OpenTermH.spine, hf]
            rw [hsp] at this; cases this
          rw [restoreExprT_app_nonconst P template recName hnc] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨f', hf', a', ha', rfl⟩ := hrest
          rcases hc with hfc | hac
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hf' hfc).imp
              Or.inl (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inl h0⟩)
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) ha' hac).imp
              Or.inr (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inr h0⟩)
        | lam A b =>
          rw [restoreExprT_lam] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨A', hA', b', hb', rfl⟩ := hrest
          rcases hc with hAc | hbc
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hA' hAc).imp
              Or.inl (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inl h0⟩)
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hb' hbc).imp
              Or.inr (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inr h0⟩)
        | pi A b =>
          rw [restoreExprT_pi] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨A', hA', b', hb', rfl⟩ := hrest
          rcases hc with hAc | hbc
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hA' hAc).imp
              Or.inl (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inl h0⟩)
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hb' hbc).imp
              Or.inr (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inr h0⟩)
        | letE A v b =>
          rw [restoreExprT_letE] at hrest
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
          obtain ⟨A', hA', v', hv', b', hb', rfl⟩ := hrest
          rcases hc with hAc | hvc | hbc
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hA' hAc).imp
              Or.inl (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inl h0⟩)
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hv' hvc).imp
              (Or.inr ∘ Or.inl) (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inr (Or.inl h0)⟩)
          · exact (ihLt (by simp only [OpenTermH.treeSize]; omega) hb' hbc).imp
              (Or.inr ∘ Or.inr) (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, Or.inr (Or.inr h0)⟩)
        | proj o i s =>
          rw [restoreExprT_proj] at hrest
          simp only [Option.map_eq_some_iff] at hrest
          obtain ⟨s', hs', rfl⟩ := hrest
          exact ihLt (a := s) (a' := s') (by simp only [OpenTermH.treeSize]; omega) hs' hc
        | bound _ => rw [restoreExprT_bound] at hrest; cases Option.some.inj hrest; exact Or.inl hc
        | free _ => rw [restoreExprT_free] at hrest; cases Option.some.inj hrest; exact Or.inl hc
        | sort _ => rw [restoreExprT_sort] at hrest; cases Option.some.inj hrest; exact Or.inl hc
        | natLit _ => rw [restoreExprT_natLit] at hrest; cases Option.some.inj hrest; exact Or.inl hc
        | strLit _ => rw [restoreExprT_strLit] at hrest; cases Option.some.inj hrest; exact Or.inl hc
        | const _ _ => simp [OpenTermH.spine] at hsp

/-- Constant provenance through `restoreBindersT`: any constant in the restored term absent from
`P` and all templates comes either verbatim from the input or via a `recName` rename. -/
theorem restoreBindersT_hasConst (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    {h : GenHead} {ls : List ULevel}
    (hP : ∀ p ∈ P, ¬ GenTerm.HasConst h ls p.2)
    (htpl : ∀ hd t, template hd = some t → ¬ GenTerm.HasConst h ls t)
    {e e' : GenTerm} (hr : restoreBindersT P template recName e = some e')
    (hc : GenTerm.HasConst h ls e') :
    GenTerm.HasConst h ls e ∨ ∃ h₀, recName h₀ = some h ∧ GenTerm.HasConst h₀ ls e := by
  unfold restoreBindersT at hr
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨body, hopen, body', hrest, rfl⟩ := hr
  rcases genTerm_hasConst_bindRaw hc with ⟨p, hp, hpc⟩ | hbody'
  · exact False.elim (hP p hp hpc)
  · have hvarsNo : ∀ {h₁ : GenHead} {v : GenTerm}, v ∈ OpenTermH.vars P → ¬ GenTerm.HasConst h₁ ls v := by
      intro _ v hv
      simp only [OpenTermH.vars, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact id
    exact (restoreExprT_hasConst P template recName hP htpl hrest hbody').imp
      (genTerm_hasConst_openBindersT hopen (fun v hv => hvarsNo hv))
      (fun ⟨h₀, hr0, h0⟩ => ⟨h₀, hr0, genTerm_hasConst_openBindersT hopen (fun v hv => hvarsNo hv) h0⟩)

open scoped Model.ProofParts

start_proof orientedRuleRhs_of_generated_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    (c : Fin ((blockSig P b syn bev).allNctors (toSortIdx b.types.length syn.registry.length j)))
    (hc_lt : c.val < (syn.genSorts j).ctors.length)
    (pm_rhs : GenTerm)
    (hrest :
      let M := restoreMaps b syn ctorNames
      let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
      let gm := G[j.val]'(by simp [G, GenerateViewsT])
      restoreBindersT syn.genP M.template M.recName
        (gm.rules[c.val]'(by simp [gm, G, GenerateViewsT]; exact hc_lt)).2.2 = some pm_rhs)
    (t_pub r_rhs : Term)
    (ht_pub : GenTerm.toTerm? pm_rhs = some t_pub)
    (hlvl : OpenTermH.LvlMapEq t_pub.toOpen r_rhs.toOpen)
    (hrecNm : ∀ t : Fin (memberCountT b syn.registry), ∃ n : Name,
      ((restoreMaps b syn ctorNames).recName (syn.genSorts t).recName).getD (syn.genSorts t).recName =
        .name n ∧
      (blockRoles P b syn bev).coord n = some (.recr .here (toSortIdx b.types.length syn.registry.length t)) ∧
      ∀ ls, r_rhs.HasConst n ls → ls = syn.recUniverses.map ULevel.param) :
    Model.OrientedRuleRhs (blockRoles P b syn bev).coord .here (blockDecor P b syn bev)
      syn.recUniverses (toSortIdx b.types.length syn.registry.length j) c r_rhs := by
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  let recLsU := syn.recUniverses.map ULevel.param
  let ids := List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')
  let major (j' : Fin (memberCountT b syn.registry)) : OpenBinderH GenHead :=
    ((syn.genSorts j').majorId,
      OpenTermH.apps (.const (syn.genSorts j').family blockLs)
        (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j').indices))
  let M_gen := ids.map fun j' =>
    ((syn.genSorts j').motiveId, OpenTermH.bindRaw false ((syn.genSorts j').indices ++ [major j']) (.sort syn.elim))
  let fxG (c' : GenCtorT (memberCountT b syn.registry))
      (h : GenIHT (memberCountT b syn.registry) c'.fields.length) : GenTerm :=
    OpenTermH.apps (.free (c'.fields[h.field.val]'h.field.isLt).1) (OpenTermH.vars h.args)
  let minor (j' : Fin (memberCountT b syn.registry))
      (c' : GenCtorT (memberCountT b syn.registry)) : OpenBinderH GenHead :=
    let cv := OpenTermH.apps (.const c'.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars c'.fields)
    let target := OpenTermH.apps (.free (syn.genSorts j').motiveId) (c'.resultIndices ++ [cv])
    let hs := c'.ihs.map fun h =>
      (h.ihId, OpenTermH.bindRaw false h.args
        (OpenTermH.apps (.free (syn.genSorts h.target).motiveId) (h.indices ++ [fxG c' h])))
    (c'.minorId, OpenTermH.bindRaw false (c'.fields ++ hs) target)
  let m_gen := ids.flatMap fun j' => (syn.genSorts j').ctors.map (minor j')
  let pre_gen := syn.genP ++ M_gen ++ m_gen
  let gc := (syn.genSorts j).ctors[c.val]'hc_lt
  let hs_gen : List GenTerm := gc.ihs.map fun h =>
    OpenTermH.bindRaw true h.args
      (OpenTermH.apps (.const (syn.genSorts h.target).recName recLsU)
        (OpenTermH.vars pre_gen ++ h.indices ++ [fxG gc h]))
  let body_gen : GenTerm :=
    OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs_gen)
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, hgenWF, _, _, _, _⟩ := hgen
  have ⟨hPcl, _, _, hMcl, hmcl, hFcl⟩ := genBinders_closedAt syn.genP syn.genSorts blockLs syn.elim hgenWF
  -- 1. Decompose the restoration (as in `genRec_rule_reads`).
  have hgmRuleEq :
      (((GenerateViewsT syn.genP syn.genSorts blockLs recLsU syn.recUniverses syn.elim syn.kFlag)[j.val]'(by
          simp [GenerateViewsT])).rules[c.val]'(by simp [GenerateViewsT]; exact hc_lt)).2.2 =
      OpenTermH.bindRaw true (syn.genP ++ (M_gen ++ m_gen ++ gc.fields)) body_gen := by
    simp only [GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
    exact congrArg (fun bs => OpenTermH.bindRaw true bs body_gen) (by simp only [List.append_assoc]; rfl)
  have hrest' : restoreBindersT syn.genP M.template M.recName
      (OpenTermH.bindRaw true (syn.genP ++ (M_gen ++ m_gen ++ gc.fields)) body_gen) = some pm_rhs := by
    change restoreBindersT syn.genP M.template M.recName _ = some pm_rhs at hrest
    rw [hgmRuleEq] at hrest
    exact hrest
  clear * - P b syn bev rs hlay ctorNames j c hc_lt pm_rhs t_pub r_rhs ht_pub hlvl hrecNm hrest' hgenSorts hgenWF hPcl hMcl hmcl hFcl

resume_proof orientedRuleRhs_of_generated_parts := by
  have hMne : M_gen ++ m_gen ++ gc.fields ≠ [] := by
    intro hnil
    have h1 : M_gen = [] := by simp at hnil; exact hnil.1
    have hpos : 0 < memberCountT b syn.registry := by
      have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega
    have hlen : M_gen.length = memberCountT b syn.registry := by simp [M_gen, ids]
    rw [h1] at hlen; simp at hlen; omega
  have hRcl : ∀ x ∈ M_gen ++ m_gen ++ gc.fields, x.2.ClosedAt 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact hMcl x h2
      · exact hmcl x h2
    · exact hFcl j ⟨c.val, hc_lt⟩ x h1
  have hclVars : ∀ (bs : List (OpenBinderH GenHead)), ∀ e ∈ OpenTermH.vars bs, e.ClosedAt 0 := by
    intro bs e he; simp only [OpenTermH.vars, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; trivial
  have hclApps : ∀ {hd : GenTerm} {xs : List GenTerm},
      hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) → (OpenTermH.apps hd xs).ClosedAt 0 := by
    intro hd xs hhd hxs; induction xs generalizing hd with
    | nil => exact hhd
    | cons a as ih' => exact ih' ⟨hhd, hxs a (by simp)⟩ (fun x hx => hxs x (by simp [hx]))
  have hBodyCl : body_gen.ClosedAt 0 := by
    apply hclApps (by trivial)
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hclVars gc.fields e h
    · simp only [hs_gen, List.mem_map] at h
      obtain ⟨ih, hih, rfl⟩ := h
      have hihS := ((hgenWF.2.2 j).2.2 ⟨c.val, hc_lt⟩).2.2.2.2 ih hih
      apply openTerm_closedAt_bindRaw (binderScopeG_closedAt hihS.2.1)
      apply hclApps (by trivial)
      intro a ha
      rcases List.mem_append.mp ha with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact hclVars pre_gen a h2
        · exact scopedG_closedAt (hihS.2.2.2 a h2)
      · simp only [List.mem_singleton] at h1; subst h1
        exact hclApps (by trivial) (hclVars ih.args)
  have htpl := restoreMaps_template_props P b syn bev ctorNames
  obtain ⟨rest', body', hrest_mapM, hbody_rest, hpm_eq⟩ :=
    restoreBindersT_decompose syn.genP M.template M.recName htpl hMne hPcl hRcl hBodyCl hrest'
  rw [list_mapM_append_iff] at hrest_mapM
  obtain ⟨Mm_rest, fields', hMm_rest, hfields_rest, rfl⟩ := hrest_mapM
  rw [list_mapM_append_iff] at hMm_rest
  obtain ⟨M_rest, m_rest, hM_rest, hm_rest, rfl⟩ := hMm_rest
  have hbodyRestEq : restoreExprT syn.genP M.template M.recName body_gen =
      ((OpenTermH.vars gc.fields ++ hs_gen).mapM (restoreExprT syn.genP M.template M.recName)).map
        (OpenTermH.apps (.free gc.minorId)) :=
    restoreExprT_apps_of_head syn.genP M.template M.recName rfl (fun _ _ h => by cases h)
      (restoreExprT_free ..) (OpenTermH.vars gc.fields ++ hs_gen)
  rw [hbodyRestEq, Option.map_eq_some_iff] at hbody_rest
  obtain ⟨bodyArgs', hbodyArgsM, rfl⟩ := hbody_rest
  rw [list_mapM_append_iff] at hbodyArgsM
  obtain ⟨vF', hs', hvF, hhs, rfl⟩ := hbodyArgsM
  rw [restoreExprT_free_vars] at hvF
  obtain rfl : vF' = OpenTermH.vars gc.fields := (Option.some.inj hvF).symm
  clear * - P b syn bev rs hlay ctorNames j c hc_lt pm_rhs t_pub r_rhs ht_pub hlvl hrecNm hgenSorts hgenWF htpl hpm_eq hM_rest hm_rest hfields_rest hhs

resume_proof orientedRuleRhs_of_generated_parts := by
  let ι := blockSig P b syn bev
  let sSort := toSortIdx b.types.length syn.registry.length j
  -- 2. Binder ids, their distinctness, and their lengths.
  have hMids := mapM_pair_fst hM_rest
  have hmids := mapM_pair_fst hm_rest
  have hFids := mapM_pair_fst hfields_rest
  have hidsFinRange : ids = List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp [ids])
    intro i hi1 hi2; simp [ids]
  have hM_names : M_gen.map Prod.fst = (List.finRange (memberCountT b syn.registry)).map
      (fun j' => (syn.genSorts j').motiveId) := by
    simp only [M_gen, List.map_map, hidsFinRange]; rfl
  have hm_names : m_gen.map Prod.fst = (List.finRange (memberCountT b syn.registry)).flatMap
      (fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) := by
    simp only [m_gen, hidsFinRange, List.map_flatMap, List.map_map]; rfl
  let Bs := syn.genP ++ (M_rest ++ m_rest ++ fields')
  have hBids : Bs.map Prod.fst = syn.genP.map Prod.fst ++ M_gen.map Prod.fst ++
      m_gen.map Prod.fst ++ gc.fields.map Prod.fst := by
    simp only [Bs, List.map_append, hMids, hmids, hFids, List.append_assoc]
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.getElem_mem hc_lt
  have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
  have hndB : (Bs.map Prod.fst).Nodup := by
    rw [hBids, hM_names, hm_names]
    exact List.Nodup.sublist (List.sublist_append_left _ _) hCtorNd
  have hflatSub : ∀ {α β : Type} (f : α → List β) (x : α) (l : List α), x ∈ l →
      (f x).Sublist (l.flatMap f) := by
    intro _ _ f x l hx; induction l with
    | nil => cases hx
    | cons a as ih' =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.sublist_append_left _ _
      · exact (ih' hx').trans (List.sublist_append_right _ _)
  have hndBA : ∀ ih ∈ gc.ihs, (Bs.map Prod.fst ++ ih.args.map Prod.fst).Nodup := by
    intro ih hih
    rw [hBids, hM_names, hm_names]
    refine List.Nodup.sublist ?_ hCtorNd
    apply List.Sublist.append (List.Sublist.refl _)
    exact (List.sublist_append_left (ih.args.map Prod.fst) _).trans
      (hflatSub (fun h => h.args.map Prod.fst ++ List.singleton h.ihId) ih gc.ihs hih)
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hMlen : M_gen.length = ι.nsorts + ι.nnested := by simp [M_gen, ids, ι, memberCountT]
  have hmlen : m_gen.length = Fin.sum ι.nctors + Fin.sum ι.auxNctors := by
    rw [← genMinors_length P b syn bev hlay]
    simp [m_gen, ids, List.length_flatMap]
  have hfrom : fromSortIdx b.types.length syn.registry.length sSort = j :=
    fromSortIdx_toSortIdx b.types.length syn.registry.length j
  have hcexp : (toExpCtorIdx P b syn bev sSort c).val = c.val := by
    have hgo : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
        (toExpCtorIdx P b syn bev s' c').val = c'.val := by
      intro s' c'; cases s' <;> rfl
    exact hgo sSort c
  have hgcAt : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc := by
    rw [hcexp, hfrom, List.getElem?_eq_getElem hc_lt]
  have hspec := genCtor_reads_spec P b syn bev hlay
    (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgcAt
  have hFlen : gc.fields.length = ι.allCtorArity sSort c := by
    rw [blockSig_allCtorArity_eq_nf P b syn bev sSort c]; exact hspec.1.1
  have hBlen : Bs.length = ι.casesEnd + ι.allCtorArity sSort c := by
    have h := congrArg List.length hBids
    simp only [List.length_map, List.length_append] at h
    rw [h, hPlen, hMlen, hmlen, hFlen]
    have hnp : ι.nparams = bev.fe.np := rfl
    simp only [IndSig.casesEnd, IndSig.motivesEnd]
    omega
  -- 3. The outer telescope and the body's spine.
  have hlead : OpenTermH.hasLeadBinders true Bs.length pm_rhs
      ((OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs')).abstractRev
        (Bs.map Prod.fst) 0) := by
    have h := OpenTermH.hasLeadBinders_bindRaw true Bs List.nil
      (OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ hs'))
    simp only [OpenTermH.abstractRev, List.nil_append] at h
    rw [hpm_eq]; exact h
  obtain ⟨doms, gbody, hpeel, hgbody⟩ := peelLams_of_hasLeadBinders _ hlead ht_pub
  obtain ⟨idoms, ibody, hipeel, hib⟩ := lvlMapEq_peelLams _ hlvl hpeel
  rw [OpenTermH.abstractRev_apps] at hgbody
  obtain ⟨hd', xs', hhd', hxs', hsp⟩ := appSpine_of_toTerm?_apps _ hgbody
  clear * - P b syn bev rs hlay ctorNames j c hc_lt ι sSort hfrom hgenSorts htpl hrecNm r_rhs idoms ibody hipeel hib gbody hd' xs' hhd' hxs' hsp gc Bs hBids hBlen hPlen hMlen hmlen hFlen hspec hndB hndBA hhs

resume_proof orientedRuleRhs_of_generated_parts := by
  -- 4. The minor premise is at `motivesEnd + globalMinorIdx`.
  have hm_names_ofFn : m_gen.map Prod.fst = ids.flatMap
      (fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) := by
    simp only [m_gen, List.map_flatMap, List.map_map]; rfl
  have hm_prim_fn_len : ∀ s₀ : Fin b.types.length,
      ((syn.genSorts (Fin.castAdd syn.registry.length s₀)).ctors.map GenCtorT.minorId).length =
        ι.nctors s₀ := by
    intro s₀
    rw [List.length_map, (hgenSorts (Fin.castAdd syn.registry.length s₀)).2.2.2.1]
    exact (bev.dims_prim_ctors s₀).symm
  have hm_aux_fn_len : ∀ a : Fin syn.registry.length,
      ((syn.genSorts (Fin.natAdd b.types.length a)).ctors.map GenCtorT.minorId).length =
        ι.auxNctors a := by
    intro a
    rw [List.length_map, (hgenSorts (Fin.natAdd b.types.length a)).2.2.2.1]
    exact (bev.dims_aux_ctors a).symm
  have hmSplit : m_gen.map Prod.fst =
      ((List.ofFn fun s₀ : Fin b.types.length => s₀).flatMap
        fun s₀ => (syn.genSorts (Fin.castAdd syn.registry.length s₀)).ctors.map GenCtorT.minorId) ++
      ((List.ofFn fun a : Fin syn.registry.length => a).flatMap
        fun a => (syn.genSorts (Fin.natAdd b.types.length a)).ctors.map GenCtorT.minorId) := by
    rw [hm_names_ofFn]
    have hidsSplit : (List.ofFn (fun j' : Fin (memberCountT b syn.registry) => j')) =
        (List.ofFn fun s₀ : Fin b.types.length => Fin.castAdd syn.registry.length s₀) ++
        (List.ofFn fun a : Fin syn.registry.length => Fin.natAdd b.types.length a) := by
      apply List.ext_getElem (by simp [memberCountT])
      intro i hi1 hi2; simp only [List.getElem_ofFn]
      by_cases hlt : i < b.types.length
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; ext; simp; omega
    simp only [ids]
    rw [hidsSplit, List.flatMap_append]
    congr 1
    · have h1 : (List.ofFn fun s₀ : Fin b.types.length => Fin.castAdd syn.registry.length s₀) =
          (List.ofFn fun s₀ : Fin b.types.length => s₀).map (Fin.castAdd syn.registry.length) := by
        apply List.ext_getElem (by simp); intro i _ _; simp
      rw [h1, List.flatMap_map]
    · have h1 : (List.ofFn fun a : Fin syn.registry.length => Fin.natAdd b.types.length a) =
          (List.ofFn fun a : Fin syn.registry.length => a).map (Fin.natAdd b.types.length) := by
        apply List.ext_getElem (by simp); intro i _ _; simp
      rw [h1, List.flatMap_map]
  let Lpre := syn.genP.map Prod.fst ++ M_gen.map Prod.fst ++ m_gen.map Prod.fst
  have hPMlen : (syn.genP.map Prod.fst ++ M_gen.map Prod.fst).length = ι.motivesEnd := by
    simp only [List.length_append, List.length_map, hPlen, hMlen]
    have hnp : ι.nparams = bev.fe.np := rfl
    simp only [IndSig.motivesEnd]; omega
  have hlen_pre : Lpre.length = ι.casesEnd := by
    simp only [Lpre, List.length_append, List.length_map, hPlen, hMlen, hmlen]
    have hnp : ι.nparams = bev.fe.np := rfl
    simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hprimLen : ((List.ofFn fun s' : Fin b.types.length => s').flatMap
      fun s' => (syn.genSorts (Fin.castAdd syn.registry.length s')).ctors.map GenCtorT.minorId).length =
      Fin.sum ι.nctors := flatMap_ofFn_length ι.nctors _ hm_prim_fn_len
  have hCaseLt : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
      (IndSig.RecrBinder.case (ι := ι) (s := s') s' c').resolve.val < ι.casesEnd := by
    intro s' c'; cases s' with
    | inl s₀ => have := (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
    | inr a => have := (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).isLt; dsimp [IndSig.RecrBinder.resolve, IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hgo : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s'))
      (hc' : c'.val < (syn.genSorts (fromSortIdx b.types.length syn.registry.length s')).ctors.length),
      Lpre[(IndSig.RecrBinder.case (ι := ι) (s := s') s' c').resolve.val]'(by
        rw [hlen_pre]; exact hCaseLt s' c') =
      ((syn.genSorts (fromSortIdx b.types.length syn.registry.length s')).ctors[c'.val]'hc').minorId := by
    intro s' c' hc'
    cases s' with
    | inl s₀ =>
      have hpos : (IndSig.RecrBinder.case (ι := ι) (s := .inl s₀) (.inl s₀) c').resolve.val =
          ι.motivesEnd + (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).val := by
        simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
      simp only [Lpre, hpos]
      rw [List.getElem_append_right (by omega)]
      have hsub0 : ι.motivesEnd + (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).val -
          (syn.genP.map Prod.fst ++ M_gen.map Prod.fst).length = (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).val := by
        rw [hPMlen]; omega
      simp only [hsub0, hmSplit]
      rw [List.getElem_append_left (by rw [hprimLen]; exact (Fin.encodeSigma ι.nctors ⟨s₀, c'⟩).isLt)]
      rw [flatMap_ofFn_getElem_encodeSigma ι.nctors _ hm_prim_fn_len s₀ c']
      simp [fromSortIdx]
    | inr a =>
      have hpos : (IndSig.RecrBinder.case (ι := ι) (s := .inr a) (.inr a) c').resolve.val =
          ι.motivesEnd + Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val := by
        simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd]
      simp only [Lpre, hpos]
      rw [List.getElem_append_right (by omega)]
      have hsub0 : ι.motivesEnd + Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val -
          (syn.genP.map Prod.fst ++ M_gen.map Prod.fst).length =
          Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val := by
        rw [hPMlen]; omega
      simp only [hsub0, hmSplit]
      rw [List.getElem_append_right (by rw [hprimLen]; omega)]
      have hsub1 : Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val -
          ((List.ofFn fun s' : Fin b.types.length => s').flatMap
            fun s' => (syn.genSorts (Fin.castAdd syn.registry.length s')).ctors.map GenCtorT.minorId).length =
          (Fin.encodeSigma ι.auxNctors ⟨a, c'⟩).val := by
        rw [hprimLen]; omega
      simp only [hsub1]
      rw [flatMap_ofFn_getElem_encodeSigma ι.auxNctors _ hm_aux_fn_len a c']
      simp [fromSortIdx]
  let pos := (IndSig.RecrBinder.case (ι := ι) (s := sSort) sSort c).resolve.val
  have hBsplit : Bs.map Prod.fst = Lpre ++ gc.fields.map Prod.fst := by
    rw [hBids]
  have hposB : (Bs.map Prod.fst)[pos]'(by simp only [List.length_map, hBlen]; have := hCaseLt sSort c; omega) =
      gc.minorId := by
    have hfromc : c.val < (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors.length := by
      rw [hfrom]; exact hc_lt
    simp only [hBsplit]
    rw [List.getElem_append_left (by rw [hlen_pre]; exact hCaseLt sSort c)]
    rw [hgo sSort c hfromc]
    dsimp only [gc]
    have hcexp2 : ∀ (j₁ j₂ : Fin (memberCountT b syn.registry))
        (hc₁ : c.val < (syn.genSorts j₁).ctors.length) (hc₂ : c.val < (syn.genSorts j₂).ctors.length),
        j₁ = j₂ → (syn.genSorts j₁).ctors[c.val]'hc₁ = (syn.genSorts j₂).ctors[c.val]'hc₂ := by
      intro j₁ j₂ hc₁ hc₂ hj
      cases hj
      rfl
    rw [hcexp2 _ _ hfromc hc_lt hfrom]
  have hpos_gG : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
      (IndSig.RecrBinder.case (ι := ι) (s := s') s' c').resolve.val =
        ι.motivesEnd + Model.globalMinorIdx s' c' := by
    intro s' c'
    cases s' with
    | inl => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd, Model.globalMinorIdx]
    | inr => simp [IndSig.RecrBinder.resolve, IndSig.motivesEnd, Model.globalMinorIdx]; omega
  have hpos_g : pos = ι.motivesEnd + Model.globalMinorIdx (ι := ι) sSort c := by
    dsimp only [pos]; exact hpos_gG sSort c
  have hg_lt : Model.globalMinorIdx (ι := ι) sSort c < Fin.sum ι.nctors + Fin.sum ι.auxNctors := by
    have := hCaseLt sSort c
    simp only [IndSig.casesEnd] at this
    change pos < _ at this
    rw [hpos_g] at this; omega
  clear * - P b syn bev rs hlay ctorNames j c ι sSort hgenSorts htpl hrecNm r_rhs idoms ibody hipeel hib gbody hd' xs' hhd' hxs' hsp gc Bs hBlen hFlen hspec hndB hndBA hhs hCaseLt hBsplit hlen_pre hposB hpos_g hg_lt

resume_proof orientedRuleRhs_of_generated_parts := by
  -- 5. The head of the body is the minor premise.
  have hBlenM : (Bs.map Prod.fst).length = ι.casesEnd + ι.allCtorArity sSort c := by
    rw [List.length_map, hBlen]
  have hposLt : pos < (Bs.map Prod.fst).length := by
    rw [hBlenM]; have := hCaseLt sSort c; omega
  have hμabs : (OpenTermH.free (Hd := GenHead) gc.minorId).abstractRev (Bs.map Prod.fst) 0 =
      .bound (0 + ((Bs.map Prod.fst).length - 1 - pos)) := by
    have h := OpenTermH.abstractRev_free_getElem (Hd := GenHead) hndB 0 pos hposLt
    rw [hposB] at h; exact h
  rw [hμabs] at hhd'
  simp only [GenTerm.toTerm?, Option.some.injEq] at hhd'
  subst hhd'
  simp only [Term.appSpine, List.nil_append] at hsp
  obtain ⟨hH, hA⟩ := lvlMapEq_appSpine hib
  rw [hsp] at hH hA
  have hHd := lvlMapEq_bound_inv hH
  -- 6. The arguments after `toTerm?`.
  have hxsLen := (list_mapM_getElem hxs').1
  have hhsLen := (list_mapM_getElem hhs).1
  have hFabs : ∀ (k : Nat) (hk : k < gc.fields.length),
      ((OpenTermH.vars gc.fields)[k]'(by simp [OpenTermH.vars]; exact hk)).abstractRev
          (Bs.map Prod.fst) 0 =
        .bound (0 + ((Bs.map Prod.fst).length - 1 - (ι.casesEnd + k))) := by
    intro k hk
    have hget : (Bs.map Prod.fst)[ι.casesEnd + k]'(by rw [hBlenM, ← hFlen]; omega) =
        (gc.fields[k]'hk).1 := by
      simp only [hBsplit]
      rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
      simp [hlen_pre]
    have h := OpenTermH.abstractRev_free_getElem (Hd := GenHead) hndB 0 (ι.casesEnd + k)
      (by rw [hBlenM, ← hFlen]; omega)
    rw [hget] at h
    simpa [OpenTermH.vars] using h
  have hnIhs : ι.allCtorNIhs sSort c = gc.ihs.length := by
    obtain ⟨hih, _⟩ := hspec.2.2
    rw [hih]
    have hgo : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')),
        ι.allCtorNIhs s' c' = (bev.ctor (fromSortIdx b.types.length syn.registry.length s')
          (toExpCtorIdx P b syn bev s' c')).recFields.length := by
      intro s' c'; cases s' <;> rfl
    exact hgo sSort c
  dsimp only [Model.OrientedRuleRhs]
  refine ⟨idoms, ibody, ?_, ?_⟩
  · have hN : ι.nparams + (ι.nsorts + ι.nnested) + (Fin.sum ι.nctors + Fin.sum ι.auxNctors) +
        ι.allCtorArity sSort c = Bs.length := by
      rw [hBlen]; simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega
    rw [hN]; exact hipeel
  rcases hS : Term.appSpine ibody with ⟨ihd, iargs⟩
  rw [hS] at hHd hA
  dsimp only at hA hHd
  have hiLen : iargs.length = xs'.length := hA.length_eq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : ∀ m a b A g : Nat, g < a + b →
        0 + (m + a + b + A - 1 - (m + g)) = A + (a + b - 1 - g) := by intros; omega
    rw [hHd, hBlenM, hpos_g]
    exact congrArg Term.bound (key _ _ _ _ _ hg_lt)
  · have hxsl : xs'.length = gc.fields.length + hs'.length := by
      rw [← hxsLen]; simp [OpenTermH.vars]
    have hhsl : hs'.length = gc.ihs.length := by
      rw [← hhsLen]; simp [hs_gen]
    rw [hiLen, hxsl, hhsl, hnIhs]
    exact congrArg (· + gc.ihs.length) hFlen
  · intro k
    have hk : k.val < gc.fields.length := by rw [hFlen]; exact k.isLt
    have hkx : k.val < xs'.length := by
      rw [← hxsLen, List.length_map, List.length_append]; simp [OpenTermH.vars]; omega
    have hki : k.val < iargs.length := by omega
    have hxk := (list_mapM_getElem hxs').2 k.val (by rw [List.length_map, List.length_append]; simp [OpenTermH.vars]; omega) hkx
    rw [List.getElem_map, List.getElem_append_left (by simp [OpenTermH.vars]; exact hk), hFabs k.val hk] at hxk
    simp only [GenTerm.toTerm?, Option.some.injEq] at hxk
    have hik := List.Forall₂.getElem hA k.val hkx hki
    rw [← hxk] at hik
    rw [List.getElem?_eq_getElem hki, lvlMapEq_bound_inv hik]
    have key2 : ∀ C A k : Nat, k < A → 0 + (C + A - 1 - (C + k)) = A - 1 - k := by intros; omega
    rw [hBlenM]
    exact congrArg (fun x => some (Term.bound x)) (key2 _ _ _ k.isLt)
  intro q
  clear * - P b syn bev rs hlay ctorNames j c q ι sSort hgenSorts htpl hrecNm r_rhs ibody hipeel gc Bs hFlen hspec hndBA hhs hBlenM hBsplit hlen_pre hnIhs hA hS iargs xs' hxs' hxsLen hiLen

resume_proof orientedRuleRhs_of_generated_parts := by
  have hcore : publicIhCoreIdx (blockDecor P b syn bev) (toSortIdx b.types.length syn.registry.length j)
      c q = q :=
    publicIhCoreIdx_blockDecor P b syn bev _ c q
  rw [hcore]
  let ev := bev.ctor (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c)
  obtain ⟨hih, hihk⟩ := hspec.2.2
  have hqIh : q.val < gc.ihs.length := by rw [← hnIhs]; exact q.isLt
  let kq : Fin ev.recFields.length := ⟨q.val, by rw [← hih]; exact hqIh⟩
  obtain ⟨hfield, hmatch⟩ := hihk kq
  let ih := gc.ihs[q.val]'hqIh
  have hihMem : ih ∈ gc.ihs := List.getElem_mem hqIh
  -- the signature's IH data is the stage's recursive exit
  have hIhArG : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')) (f : Fin (ι.allCtorNIhs s' c')),
      ι.allCtorIhArity s' c' f =
        (bev.ctor (fromSortIdx b.types.length syn.registry.length s') (toExpCtorIdx P b syn bev s' c')).recArity
          ⟨f.val, by cases s' <;> exact f.isLt⟩ := by
    intro s' c' f; cases s' <;> rfl
  have hIhTgG : ∀ (s' : ι.SortIdx) (c' : Fin (ι.allNctors s')) (f : Fin (ι.allCtorNIhs s' c')),
      ι.allCtorIhTarget s' c' f = toSortIdx b.types.length syn.registry.length
        ((bev.ctor (fromSortIdx b.types.length syn.registry.length s') (toExpCtorIdx P b syn bev s' c')).recTargetFin
          ⟨f.val, by cases s' <;> exact f.isLt⟩) := by
    intro s' c' f; cases s' <;> rfl
  have hPubF := blockDecor_ihFieldPos_val P b syn bev sSort c q
  clear * - P b syn bev rs hlay ctorNames j c q ι sSort hgenSorts htpl hrecNm r_rhs ibody hipeel gc Bs hFlen hndBA hhs hBlenM hBsplit hlen_pre hA hS iargs xs' hxs' hxsLen hiLen ev kq ih hqIh hihMem hfield hmatch hIhArG hIhTgG hPubF

resume_proof orientedRuleRhs_of_generated_parts := by
  cases hex : ev.exit (ev.recFields[kq])
  case ordinary =>
    simp only [ev] at hex
    rw [hex] at hmatch; exact hmatch.elim
  rename_i arityR Δ t' κ hΔ hconv
  simp only [ev] at hex
  rw [hex] at hmatch
  obtain ⟨htarget, hargsLen, hidxLen, _, _⟩ := hmatch
  clear * - P b syn bev rs hlay ctorNames j c q ι sSort hgenSorts htpl hrecNm r_rhs ibody hipeel gc Bs hFlen hndBA hhs hBlenM hBsplit hlen_pre hA hS iargs xs' hxs' hxsLen hiLen ih hqIh hihMem hfield htarget hargsLen hidxLen arityR hPubF hIhArG hIhTgG ev kq hex

resume_proof orientedRuleRhs_of_generated_parts := by
  have hrecEx : ev.recExit kq = ⟨arityR, t', Δ, κ⟩ :=
    recExitAux_eq ev (ev.recFields[kq]) (ev.recFields_get_isRec kq) hex
  have hIhAr : ι.allCtorIhArity sSort c q = arityR := by
    rw [hIhArG sSort c q]
    change (ev.recExit kq).arity = arityR
    rw [hrecEx]
  have hIhTg : ι.allCtorIhTarget sSort c q = toSortIdx b.types.length syn.registry.length ih.target := by
    rw [hIhTgG sSort c q]
    change toSortIdx _ _ (ev.recExit kq).target = _
    rw [hrecEx]
    exact congrArg _ htarget.symm
  have hPubF' : ((blockDecor P b syn bev).ctorPerm sSort c).toLean (ι.allCtorIhFieldPos sSort c q) =
      ⟨ih.field.val, by rw [hFlen.symm]; exact ih.field.isLt⟩ := by
    apply Fin.ext; rw [hPubF]; exact hfield.symm
  have hIhAr' : (blockSig P b syn bev).allCtorIhArity (toSortIdx b.types.length syn.registry.length j)
      c q = arityR := hIhAr
  have hIhTg' : (blockSig P b syn bev).allCtorIhTarget (toSortIdx b.types.length syn.registry.length j)
      c q = toSortIdx b.types.length syn.registry.length ih.target := hIhTg
  clear * - P b syn bev rs hlay ctorNames j c q ι sSort hgenSorts htpl hrecNm r_rhs ibody hipeel gc Bs hFlen hndBA hhs hBlenM hBsplit hlen_pre hA hS iargs xs' hxs' hxsLen hiLen ih hqIh hihMem hfield htarget hargsLen hidxLen arityR hPubF' hIhAr' hIhTg'

resume_proof orientedRuleRhs_of_generated_parts := by
  have hcasesEnd : ι.casesEnd = ι.nparams + (ι.nsorts + ι.nnested) +
      (Fin.sum ι.nctors + Fin.sum ι.auxNctors) := by
    simp only [IndSig.casesEnd, IndSig.motivesEnd, Nat.add_assoc]
  -- the restored IH node
  have hhsq := (list_mapM_getElem hhs).2 q.val (by simp [hs_gen]; exact hqIh)
    (by rw [← (list_mapM_getElem hhs).1]; simp [hs_gen]; exact hqIh)
  simp only [hs_gen, List.getElem_map] at hhsq
  obtain ⟨args', X', hhsEq, hargsIds, hX'⟩ :=
    restoreExprT_bindRaw_lam syn.genP M.template M.recName htpl ih.args _ hhsq
  have htn : M.template (syn.genSorts ih.target).recName = none := by
    have hrh := (hgenSorts ih.target).2.1
    unfold recHead at hrh
    split at hrh
    · rw [Option.some.inj hrh]; rfl
    · split at hrh
      · rw [Option.some.inj hrh]; rfl
      · cases hrh
  obtain ⟨ys', hys', hX'Eq⟩ := restoreExprT_apps_recConst syn.genP M.template M.recName htn recLsU _ hX'
  obtain ⟨n, hnName, hnCoord, hnHas⟩ := hrecNm ih.target
  rw [hnName] at hX'Eq
  rw [list_mapM_append_iff] at hys'
  obtain ⟨ys₁, fxL, hys₁, hfxL, rfl⟩ := hys'
  rw [list_mapM_append_iff] at hys₁
  obtain ⟨preL, idxL, hpreL, hidxL, rfl⟩ := hys₁
  rw [restoreExprT_free_vars] at hpreL
  obtain rfl : preL = OpenTermH.vars pre_gen := (Option.some.inj hpreL).symm
  have hfxSelf : restoreExprT syn.genP M.template M.recName (fxG gc (gc.ihs[q.val]'hqIh)) =
      some (fxG gc (gc.ihs[q.val]'hqIh)) :=
    restoreExprT_free_vars_apps syn.genP M.template M.recName _ (gc.ihs[q.val]'hqIh).args
  simp only [List.mapM_cons, List.mapM_nil, hfxSelf, bind, Option.bind_some, pure,
    Option.some.injEq] at hfxL
  subst hfxL
  have hidxLLen : idxL.length = ih.indices.length := (list_mapM_getElem hidxL).1.symm
  -- lengths of the IH telescope and of the full binder prefix
  have hargsLen' : args'.length = ih.args.length := by
    have := congrArg List.length hargsIds; simpa using this
  have hpreLen : pre_gen.length = ι.casesEnd := by
    have h := hlen_pre
    simp only [Lpre, List.length_append, List.length_map] at h
    simp only [pre_gen, List.length_append]; exact h
  clear * - P b syn bev rs hlay ctorNames j c q ι sSort hrecNm r_rhs ibody hipeel gc Bs hFlen hndBA hhs hBlenM hBsplit hlen_pre hA hS iargs xs' hxs' hxsLen hiLen ih hqIh hihMem hfield htarget hargsLen hidxLen arityR hPubF' hIhAr' hIhTg' hcasesEnd args' X' hhsEq hargsIds hX'Eq n hnCoord hnHas idxL hidxLLen hargsLen' hpreLen

resume_proof orientedRuleRhs_of_generated_parts := by
  -- the IH node under the outer binders
  have hFvars : (OpenTermH.vars (Hd := GenHead) gc.fields).length = ι.allCtorArity sSort c := by
    simp only [OpenTermH.vars, List.length_map]; exact hFlen
  have hAq : ι.allCtorArity sSort c + q.val < xs'.length := by
    rw [← hxsLen, List.length_map, List.length_append, hFvars, ← (list_mapM_getElem hhs).1]
    simp [hs_gen]; exact hqIh
  have hxq := (list_mapM_getElem hxs').2 (ι.allCtorArity sSort c + q.val)
    (by rw [(list_mapM_getElem hxs').1]; exact hAq) hAq
  rw [List.getElem_map, List.getElem_append_right (by rw [hFvars]; omega)] at hxq
  have hqidx : ι.allCtorArity sSort c + q.val - (OpenTermH.vars (Hd := GenHead) gc.fields).length = q.val := by
    rw [hFvars]; omega
  simp only [hqidx] at hxq
  rw [hhsEq] at hxq
  have hlead2 := OpenTermH.hasLeadBinders_bindRaw true args' (Bs.map Prod.fst) X'
  obtain ⟨gDoms, gIhB, hgpeel, hgIhB⟩ := peelLams_of_hasLeadBinders _ hlead2 hxq
  have hiq : ι.allCtorArity sSort c + q.val < iargs.length := by omega
  have hLq := List.Forall₂.getElem hA _ hAq hiq
  obtain ⟨ihDoms, ihBody, hipeel2, hib2⟩ := lvlMapEq_peelLams _ hLq hgpeel
  rw [hX'Eq, OpenTermH.abstractRev_apps, OpenTermH.abstractRev_const] at hgIhB
  obtain ⟨rh', rys, hrh', hrys, hrsp⟩ := appSpine_of_toTerm?_apps _ hgIhB
  simp only [GenTerm.toTerm?, Option.some.injEq] at hrh'
  subst hrh'
  simp only [Term.appSpine, List.nil_append] at hrsp
  obtain ⟨hH2, hA2⟩ := lvlMapEq_appSpine hib2
  rw [hrsp] at hH2 hA2
  dsimp only at hH2 hA2
  obtain ⟨ls', hls'⟩ := lvlMapEq_const_inv hH2
  have hHas : r_rhs.HasConst n ls' := by
    have h1 : ihBody.HasConst n ls' :=
      Term.hasConst_of_appSpine_head (by rw [hls']; exact ⟨rfl, rfl⟩)
    have h2 := Term.hasConst_of_peelLams _ hipeel2 h1
    have h3 : ibody.HasConst n ls' :=
      Term.hasConst_of_appSpine_arg (a := iargs[ι.allCtorArity sSort c + q.val]'hiq)
        (by rw [hS]; exact List.getElem_mem hiq) h2
    exact Term.hasConst_of_peelLams _ hipeel h3
  have hls'Eq := hnHas ls' hHas
  clear * - P b syn bev rs hlay ctorNames j c q ι sSort gc Bs hFlen hndBA hBlenM hBsplit hlen_pre iargs ih hqIh hihMem hfield htarget hargsLen hidxLen arityR hPubF' hIhAr' hIhTg' hcasesEnd args' hargsIds n hnCoord idxL hidxLLen hargsLen' hpreLen hiq ihDoms ihBody hipeel2 rys hrys hA2 ls' hls' hls'Eq

resume_proof orientedRuleRhs_of_generated_parts := by
  -- ids and lengths of the extended prefix
  have hndQ : (Bs.map Prod.fst ++ args'.map Prod.fst).Nodup := by
    rw [hargsIds]; exact hndBA ih hihMem
  have hLenQ : (Bs.map Prod.fst ++ args'.map Prod.fst).length =
      ι.casesEnd + ι.allCtorArity sSort c + arityR := by
    rw [List.length_append, hBlenM, List.length_map, hargsLen', hargsLen]
  have hLpre : Lpre = pre_gen.map Prod.fst := by simp [Lpre, pre_gen]
  have hrysLen := (list_mapM_getElem hrys).1
  have hrArgsLen : (Term.appSpine ihBody).2.length = rys.length := hA2.length_eq.symm
  refine ⟨iargs[ι.allCtorArity sSort c + q.val]'hiq, ihDoms, ihBody, n,
    List.getElem?_eq_getElem hiq, ?_, ?_, ?_⟩
  · rw [hIhAr', ← hargsLen, ← hargsLen']; exact hipeel2
  · rw [hIhTg']; exact hnCoord
  rcases hS2 : Term.appSpine ihBody with ⟨rHd, rArgs⟩
  rw [hS2] at hls' hrArgsLen hA2
  dsimp only at hls' hrArgsLen hA2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hls', hls'Eq]
  · rw [hrArgsLen, ← hrysLen]
    simp only [List.length_map, List.length_append, OpenTermH.vars, List.length_singleton,
      hpreLen, hidxLLen, hIhTg', blockSig_allNindices_toSortIdx]
    have h1 : ih.indices.length = bev.fe.nidx ih.target := by rw [htarget]; exact hidxLen
    rw [h1, hcasesEnd]
  · intro bb
    have hbbC : bb.val < ι.casesEnd := by have := bb.isLt; rw [hcasesEnd]; exact this
    have hbb : bb.val < pre_gen.length := by rw [hpreLen]; exact hbbC
    have hbr : bb.val < rys.length := by
      rw [← hrysLen]; simp [OpenTermH.vars]; omega
    have hbA : bb.val < rArgs.length := by omega
    have hyb := (list_mapM_getElem hrys).2 bb.val (by rw [hrysLen]; exact hbr) hbr
    rw [List.getElem_map, List.getElem_append_left (by simp [OpenTermH.vars]; omega),
      List.getElem_append_left (by simp [OpenTermH.vars]; omega)] at hyb
    have hget : (Bs.map Prod.fst ++ args'.map Prod.fst)[bb.val]'(by rw [hLenQ]; omega) =
        (pre_gen[bb.val]'hbb).1 := by
      rw [List.getElem_append_left (by rw [hBlenM]; omega)]
      simp only [hBsplit]
      rw [List.getElem_append_left (by rw [hlen_pre]; exact hbbC)]
      simp [hLpre]
    have habs := OpenTermH.abstractRev_free_getElem (Hd := GenHead) hndQ 0 bb.val
      (by rw [hLenQ]; omega)
    rw [hget] at habs
    simp only [OpenTermH.vars, List.getElem_map] at hyb
    rw [habs] at hyb
    simp only [GenTerm.toTerm?, Option.some.injEq] at hyb
    have hrb := List.Forall₂.getElem hA2 bb.val hbr hbA
    rw [← hyb] at hrb
    rw [List.getElem?_eq_getElem hbA, lvlMapEq_bound_inv hrb, hLenQ, hIhAr']
    have key3 : ∀ C C' A I k : Nat, C = C' → k < C →
        0 + (C + A + I - 1 - k) = I + A + (C' - 1 - k) := by
      intros; omega
    exact congrArg (fun x => some (Term.bound x)) (key3 _ _ _ _ _ hcasesEnd hbbC)
  clear * - P b syn bev j c q ι sSort gc Bs hFlen hBlenM hBsplit hlen_pre ih hqIh hfield htarget hargsLen hidxLen hPubF' hIhAr' hIhTg' hcasesEnd args' hargsIds idxL hidxLLen hargsLen' hpreLen rys hrys hA2 hrysLen hrArgsLen rArgs hndQ hLenQ

resume_proof orientedRuleRhs_of_generated_parts := by
  have hm : pre_gen.length + idxL.length < rys.length := by
    rw [← hrysLen]; simp [OpenTermH.vars]
  have hmA : pre_gen.length + idxL.length < rArgs.length := by omega
  refine ⟨rArgs[pre_gen.length + idxL.length]'hmA, ?_, ?_⟩
  · have hidx_eq : ι.nparams + (ι.nsorts + ι.nnested) + (Fin.sum ι.nctors + Fin.sum ι.auxNctors) +
        ι.allNindices (ι.allCtorIhTarget sSort c q) = pre_gen.length + idxL.length := by
      rw [hpreLen, hidxLLen, hIhTg', blockSig_allNindices_toSortIdx]
      have h1 : ih.indices.length = bev.fe.nidx ih.target := by rw [htarget]; exact hidxLen
      rw [h1, hcasesEnd]
    rw [hidx_eq]; exact List.getElem?_eq_getElem hmA
  have hym := (list_mapM_getElem hrys).2 (pre_gen.length + idxL.length)
    (by rw [(list_mapM_getElem hrys).1]; exact hm) hm
  have hsel : ((OpenTermH.vars pre_gen ++ idxL ++ [fxG gc (gc.ihs[q.val]'hqIh)]).map
      (·.abstractRev (Bs.map Prod.fst ++ args'.map Prod.fst) 0))[pre_gen.length + idxL.length]'(by
        simp [OpenTermH.vars]) =
      (fxG gc (gc.ihs[q.val]'hqIh)).abstractRev (Bs.map Prod.fst ++ args'.map Prod.fst) 0 := by
    rw [List.getElem_map]
    rw [List.getElem_append_right (by simp [OpenTermH.vars])]
    simp [OpenTermH.vars]
  rw [hsel] at hym
  -- the abstracted major premise
  have hfield : ih.field.val < gc.fields.length := ih.field.isLt
  have hfget : (Bs.map Prod.fst ++ args'.map Prod.fst)[ι.casesEnd + ih.field.val]'(by
      rw [hLenQ, ← hFlen]; omega) = (gc.fields[ih.field.val]'hfield).1 := by
    rw [List.getElem_append_left (by rw [hBlenM, ← hFlen]; omega)]
    simp only [hBsplit]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
    simp [hlen_pre]
  have hfabs := OpenTermH.abstractRev_free_getElem (Hd := GenHead) hndQ 0 (ι.casesEnd + ih.field.val)
    (by rw [hLenQ, ← hFlen]; omega)
  rw [hfget] at hfabs
  have hargAbs : (OpenTermH.vars (Hd := GenHead) ih.args).map
      (·.abstractRev (Bs.map Prod.fst ++ args'.map Prod.fst) 0) =
      (List.finRange ih.args.length).map fun x =>
        OpenTermH.bound (0 + ((Bs.map Prod.fst ++ args'.map Prod.fst).length - 1 -
          ((Bs.map Prod.fst).length + x.val))) := by
    apply List.ext_getElem (by simp [OpenTermH.vars])
    intro x hx1 hx2
    have hxl : x < ih.args.length := by simpa [OpenTermH.vars] using hx1
    have hxget : (Bs.map Prod.fst ++ args'.map Prod.fst)[(Bs.map Prod.fst).length + x]'(by
        simp only [List.length_append, List.length_map, hargsLen']; omega) = (ih.args[x]'hxl).1 := by
      rw [List.getElem_append_right (by omega)]
      simp [hargsIds]
    have hxa := OpenTermH.abstractRev_free_getElem (Hd := GenHead) hndQ 0 ((Bs.map Prod.fst).length + x)
      (by simp only [List.length_append, List.length_map, hargsLen']; omega)
    rw [hxget] at hxa
    simp [OpenTermH.vars, hxa]
  simp only [fxG] at hym
  rw [OpenTermH.abstractRev_apps, hargAbs] at hym
  have hfabs' : (OpenTermH.free (Hd := GenHead) (gc.fields[(gc.ihs[q.val]'hqIh).field.val]'(gc.ihs[q.val]'hqIh).field.isLt).1).abstractRev
      (Bs.map Prod.fst ++ args'.map Prod.fst) 0 =
      .bound (0 + ((Bs.map Prod.fst ++ args'.map Prod.fst).length - 1 - (ι.casesEnd + ih.field.val))) := hfabs
  rw [hfabs'] at hym
  obtain ⟨mh, mxs, hmh, hmxs, hmsp⟩ := appSpine_of_toTerm?_apps _ hym
  simp only [GenTerm.toTerm?, Option.some.injEq] at hmh
  subst hmh
  clear * - ι sSort c q Bs gc ih hfield hFlen hPubF' hIhAr' hLenQ hargsLen hargsLen' args' hm hmA hA2 mxs hmxs hmsp

finish_proof orientedRuleRhs_of_generated_parts := by
  have hmxsEq : mxs = (List.finRange ih.args.length).map fun x =>
      Term.bound (0 + ((Bs.map Prod.fst ++ args'.map Prod.fst).length - 1 -
        ((Bs.map Prod.fst).length + x.val))) := by
    have hgo : ∀ (l : List Nat) (ts : List Term),
        (l.map fun k => (OpenTermH.bound (Hd := GenHead) k)).mapM GenTerm.toTerm? = some ts →
        ts = l.map Term.bound := by
      intro l; induction l with
      | nil => intro ts h; simpa using h.symm
      | cons a as ih' =>
        intro ts h
        simp only [List.map_cons, List.mapM_cons, GenTerm.toTerm?, bind, Option.bind_some,
          Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨ts', hts', rfl⟩ := h
        rw [ih' ts' hts']; rfl
    have h := hgo ((List.finRange ih.args.length).map fun x =>
      0 + ((Bs.map Prod.fst ++ args'.map Prod.fst).length - 1 - ((Bs.map Prod.fst).length + x.val))) mxs
      (by simpa [List.map_map, Function.comp_def] using hmxs)
    simpa [List.map_map, Function.comp_def] using h
  simp only [Term.appSpine, List.nil_append] at hmsp
  have hLm := List.Forall₂.getElem hA2 _ hm hmA
  obtain ⟨hHm, hAm⟩ := lvlMapEq_appSpine hLm
  rw [hmsp] at hHm hAm
  dsimp only at hHm hAm
  have hbinv : ∀ (l : List Nat) (l' : List Term),
      List.Forall₂ (fun a a' : Term => OpenTermH.LvlMapEq a.toOpen a'.toOpen) (l.map Term.bound) l' →
      l' = l.map Term.bound := by
    intro l; induction l with
    | nil => intro l' h; cases h; rfl
    | cons a as ih' =>
      intro l' h
      cases h with
      | cons ha hr => rw [lvlMapEq_bound_inv ha, ih' _ hr]; rfl
  have hmxs' : mxs = ((List.finRange ih.args.length).map fun x =>
      0 + ((Bs.map Prod.fst ++ args'.map Prod.fst).length - 1 -
        ((Bs.map Prod.fst).length + x.val))).map Term.bound := by
    rw [hmxsEq, List.map_map]; rfl
  rw [hmxs'] at hAm
  have hfinal := hbinv _ _ hAm
  rw [Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · rw [lvlMapEq_bound_inv hHm, hPubF', hIhAr', hLenQ]
    simp only
    have key4 : ∀ C A I f : Nat, f < A → 0 + (C + A + I - 1 - (C + f)) = I + (A - 1 - f) := by
      intros; omega
    exact congrArg Term.bound (key4 _ _ _ _ (by rw [← hFlen]; exact hfield))
  · rw [hfinal, hIhAr', ← hargsLen, List.map_map]
    apply List.map_congr_left
    intro x _
    have hlenA : (args'.map Prod.fst).length = ih.args.length := by simp [hargsLen']
    have key5 : ∀ B I y : Nat, y < I → 0 + (B + I - 1 - (B + y)) = I - 1 - y := by
      intros; omega
    simp only [Function.comp_apply]
    rw [List.length_append, hlenA]
    exact congrArg Term.bound (key5 _ _ _ x.isLt)

/-- D6 at the installing step: an installed rule's right-hand side has the oriented shape, read
off the generated rule it restores (`GenerateViewsT`, `RestoreViewsT`) and installs up to level
values (`InstalledPackageT`), whose recursor heads keep the row's literal levels (`HasConst`). -/
theorem orientedRuleRhs_of_generated (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    (c : Fin ((blockSig P b syn bev).allNctors (toSortIdx b.types.length syn.registry.length j)))
    (hc_lt : c.val < (syn.genSorts j).ctors.length)
    (pm_rhs : GenTerm)
    (hrest :
      let M := restoreMaps b syn ctorNames
      let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
      let gm := G[j.val]'(by simp [G, GenerateViewsT])
      restoreBindersT syn.genP M.template M.recName
        (gm.rules[c.val]'(by simp [gm, G, GenerateViewsT]; exact hc_lt)).2.2 = some pm_rhs)
    (t_pub r_rhs : Term)
    (ht_pub : GenTerm.toTerm? pm_rhs = some t_pub)
    (hlvl : OpenTermH.LvlMapEq t_pub.toOpen r_rhs.toOpen)
    (hrecNm : ∀ t : Fin (memberCountT b syn.registry), ∃ n : Name,
      ((restoreMaps b syn ctorNames).recName (syn.genSorts t).recName).getD (syn.genSorts t).recName =
        .name n ∧
      (blockRoles P b syn bev).coord n = some (.recr .here (toSortIdx b.types.length syn.registry.length t)) ∧
      ∀ ls, r_rhs.HasConst n ls → ls = syn.recUniverses.map ULevel.param) :
    Model.OrientedRuleRhs (blockRoles P b syn bev).coord .here (blockDecor P b syn bev)
      syn.recUniverses (toSortIdx b.types.length syn.registry.length j) c r_rhs := by
  exact orientedRuleRhs_of_generated_parts P b syn bev hlay ctorNames j c hc_lt pm_rhs
    hrest t_pub r_rhs ht_pub hlvl hrecNm

start_proof blockOf_recursor_rules_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r)
    {np ni nm nmin : Nat} {rules : List Rule} {kf : Bool} {ind : Name}
    (hk : r.kind = .recursor np ni nm nmin rules kf ind) :
    let ι := blockSig P b syn bev
    let sSort := toSortIdx b.types.length syn.registry.length j
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let ρ₁ := blockRoles P b syn bev
    ∃ hlen : rules.length = ι.allNctors sSort,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors sSort) := c.cast hlen
        rule.nfields = ι.allCtorArity sSort c' ∧
        (∀ s (hs : sSort = .inl s),
          ρ₁.coord rule.ctor = some (.ctor .here s (c'.cast (by rw [hs])))) ∧
        (∀ a (ha : sSort = .inr a),
          let aux := (E₁.get .here).block.auxSorts a
          ρ₁.coord rule.ctor = some (.ctor aux.head aux.sort
            ((c'.cast (by rw [ha])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs ρ₁.coord .here (blockDecor P b syn bev) r.params sSort c' rule.rhs := by
  intro ι sSort E₁ ρ₁
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ctorNames, hctorRows, hgenSorts, -, pkg, hrestPkg, htoMem, hinst⟩ := hgen
  obtain ⟨hpkgLen, hpkgSpec⟩ := restoreViewsT_unify P b syn bev hlay ctorNames pkg hrestPkg
  let M := restoreMaps b syn ctorNames
  let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
    (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
  have hGlen : G.length = memberCountT b syn.registry := by simp [G, GenerateViewsT]
  obtain ⟨hrestLen, hrestGet⟩ := list_mapM_getElem htoMem
  have hrestLen' : syn.restored.length = memberCountT b syn.registry := hrestLen.symm.trans hpkgLen
  -- the installed recursor row of every member, and its name
  have hrowAt : ∀ t : Fin (memberCountT b syn.registry), ∃ rt n,
      rs[b.types.length + totalCtorsT b + t.val]? = some rt ∧ rt.name = n ∧
      (M.recName (syn.genSorts t).recName).getD (syn.genSorts t).recName = .name n ∧
      n ∈ syn.restored.map (·.name) := by
    intro t
    obtain ⟨hn, -, -, -, -, -, -, -, -, -, -⟩ := hpkgSpec t
    obtain ⟨rt, hrt, hrtName, -⟩ := hinst.2 ⟨t.val, by rw [hrestLen']; exact t.isLt⟩
    have hpmt := hrestGet t.val (by omega) (by omega)
    unfold GeneratedMemberG.toMemberT? at hpmt
    have hgmName : (G[t.val]'(by rw [hGlen]; exact t.isLt)).name = (syn.genSorts t).recName := by
      simp only [G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
    cases hpmN : (pkg[t.val]'(by rw [hpkgLen]; exact t.isLt)).name with
    | privFam _ | privCtor _ _ | privRec _ => simp [hpmN] at hpmt
    | name pmName =>
      cases hpmO : (pkg[t.val]'(by rw [hpkgLen]; exact t.isLt)).owner with
      | privFam _ | privCtor _ _ | privRec _ => simp [hpmN, hpmO] at hpmt
      | name pmOwner =>
        simp only [hpmN, hpmO, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hpmt
        obtain ⟨_, _, _, _, hrmEq⟩ := hpmt
        have hrtN : rt.name = pmName := by
          simp only [Fin.getElem_fin] at hrtName
          rw [hrtName, ← hrmEq]
        refine ⟨rt, pmName, hrt, hrtN, ?_, ?_⟩
        · rw [← hgmName, ← hn, hpmN]
        · rw [← hrtN, hrtName]
          exact List.mem_map_of_mem (List.getElem_mem _)
  -- the row of member `j`
  obtain ⟨-, -, hpm_univs, -, -, -, -, -, -, hpm_rlen, hpm_rules⟩ := hpkgSpec j
  let pm := pkg[j.val]'(by rw [hpkgLen]; exact j.isLt)
  let gm := G[j.val]'(by rw [hGlen]; exact j.isLt)
  let rm := syn.restored[(⟨j.val, by omega⟩ : Fin syn.restored.length)]
  have hrmSpec : pm.toMemberT? = some rm := hrestGet j.val (by omega) (by omega)
  obtain ⟨r', hr', -, hr_params, -, -, -, -, r_rules, hr_kind, hr_rules_f2⟩ :=
    hinst.2 ⟨j.val, by omega⟩
  have hrEq : r' = r := by rw [hr] at hr'; exact Option.some.inj hr'.symm
  subst r'
  have hgmUnivs : gm.universes = syn.recUniverses := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  have hrParamsEq : r.params = syn.recUniverses := by
    rw [hr_params]; change rm.universes = syn.recUniverses
    unfold GeneratedMemberG.toMemberT? at hrmSpec
    cases hpmN : pm.name with
    | privFam _ | privCtor _ _ | privRec _ => simp [hpmN] at hrmSpec
    | name pmName =>
      cases hpmO : pm.owner with
      | privFam _ | privCtor _ _ | privRec _ => simp [hpmN, hpmO] at hrmSpec
      | name pmOwner =>
        simp only [hpmN, hpmO, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrmSpec
        obtain ⟨_, _, _, _, hrmEq⟩ := hrmSpec
        rw [← hrmEq, hpm_univs, hgmUnivs]
  rw [hk] at hr_kind
  simp only [Kind.recursor.injEq] at hr_kind
  obtain ⟨-, -, -, -, rfl, -, -⟩ := hr_kind
  -- rules and constructors
  have hf2Len : rules.length = rm.rules.length := hr_rules_f2.length_eq
  have hrmRules : ∃ rmRules, pm.rules.mapM (fun (hd, nf, rhs) => do
      let .name cn := hd | none
      let rhs' ← rhs.toTerm?
      pure (⟨cn, nf, rhs'⟩ : Rule)) = some rmRules ∧ rmRules = rm.rules := by
    unfold GeneratedMemberG.toMemberT? at hrmSpec
    cases hpmN : pm.name with
    | privFam _ | privCtor _ _ | privRec _ => simp [hpmN] at hrmSpec
    | name pmName =>
      cases hpmO : pm.owner with
      | privFam _ | privCtor _ _ | privRec _ => simp [hpmN, hpmO] at hrmSpec
      | name pmOwner =>
        simp only [hpmN, hpmO, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrmSpec
        obtain ⟨_, _, rmRules, hrmRulesM, hrmEq⟩ := hrmSpec
        exact ⟨rmRules, hrmRulesM, congrArg GeneratedMemberT.rules hrmEq⟩
  obtain ⟨rmRules, hrmRulesM, hrmRulesEq⟩ := hrmRules
  have hrmRulesLen : rm.rules.length = pm.rules.length := by
    rw [← hrmRulesEq]; exact ((list_mapM_getElem hrmRulesM).1).symm
  have hgmRulesLen : gm.rules.length = (syn.genSorts j).ctors.length := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, List.length_map]
  have hallCtorsEq : (syn.genSorts j).ctors.length = ι.allNctors sSort := by
    have hlenEq : ∀ s' : ι.SortIdx, s' = sSort →
        (syn.genSorts j).ctors.length = ι.allNctors s' := by
      intro s' hs'
      rw [(hgenSorts j).2.2.2.1]
      cases s' with
      | inl s₀ =>
        have hj : j.val = s₀.val := by
          have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
          change fromSortIdx b.types.length syn.registry.length sSort = j at h1
          rw [← hs'] at h1; exact (congrArg Fin.val h1).symm
        rw [hj]; exact (bev.dims_prim_ctors s₀).symm
      | inr a =>
        have hj : j.val = b.types.length + a.val := by
          have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
          change fromSortIdx b.types.length syn.registry.length sSort = j at h1
          rw [← hs'] at h1; exact (congrArg Fin.val h1).symm
        rw [hj]; exact (bev.dims_aux_ctors a).symm
    exact hlenEq sSort rfl
  have hlen : rules.length = ι.allNctors sSort := by
    rw [hf2Len, hrmRulesLen, hpm_rlen, hgmRulesLen, hallCtorsEq]
  clear * - P b syn bev rs hlay j r rules ι sSort E₁ ρ₁ hlen hgmRulesLen hallCtorsEq hgenSorts hctorRows ctorNames hrowAt hrParamsEq hr_rules_f2 hrmRulesM hrmRulesEq hpm_rules gm G rm pm hrmRulesLen hpm_rlen hf2Len

resume_proof blockOf_recursor_rules_parts := by
  refine ⟨hlen, fun c => ?_⟩
  have hidx_lt : c.val < rules.length := c.isLt
  have hidx_gm : c.val < gm.rules.length := by omega
  have hc_gen : c.val < (syn.genSorts j).ctors.length := by omega
  obtain ⟨hrl_ctor, hrl_nf, hrl_lvl, -, hrl_has⟩ :=
    List.Forall₂.getElem hr_rules_f2 c.val hidx_lt (by rw [← hr_rules_f2.length_eq]; exact hidx_lt)
  have hpr_toM0 := (list_mapM_getElem hrmRulesM).2 c.val (by omega) (by rw [hrmRulesEq]; omega)
  obtain ⟨hpr_lbl, hpr_nf, hpr_rest⟩ := hpm_rules c.val hidx_gm
  let gc := (syn.genSorts j).ctors[c.val]'hc_gen
  have hgcHead : some gc.name = ctorHead b syn j.val c.val :=
    ((hgenSorts j).2.2.2.2 ⟨c.val, by rw [← (hgenSorts j).2.2.2.1]; exact hc_gen⟩ gc
      (List.getElem?_eq_getElem hc_gen)).1
  have hgr1 : (gm.rules[c.val]'hidx_gm).1 = gc.name := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, gc]
  have hgrNf : (gm.rules[c.val]'hidx_gm).2.1 = gc.fields.length := by
    simp only [gm, G, GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, gc]
  rcases hprEq : pm.rules[c.val]'(by omega) with ⟨prHd, prNf, prRhs⟩
  rw [hprEq] at hpr_toM0 hpr_lbl hpr_nf hpr_rest
  dsimp only at hpr_toM0 hpr_lbl hpr_nf hpr_rest
  cases prHd
  case privFam | privCtor | privRec => cases hpr_toM0
  rename_i prCtorName
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hpr_toM0
  obtain ⟨giRhs, hgiRhs, hgiEq⟩ := hpr_toM0
  have hgiEq' : (⟨prCtorName, prNf, giRhs⟩ : Rule) = rm.rules[c.val]'(by omega) := by
    simpa only [hrmRulesEq] using hgiEq
  have hgiCtor : (rm.rules[c.val]'(by omega)).ctor = prCtorName := (congrArg Rule.ctor hgiEq').symm
  have hgiNf : (rm.rules[c.val]'(by omega)).nfields = prNf := (congrArg Rule.nfields hgiEq').symm
  have hgiRhsEq : GenTerm.toTerm? prRhs = some (rm.rules[c.val]'(by omega)).rhs := by
    rw [← congrArg Rule.rhs hgiEq']; exact hgiRhs
  -- the field count
  have hcexp : ∀ (s' : ι.SortIdx) (c'' : Fin (ι.allNctors s')),
      (toExpCtorIdx P b syn bev s' c'').val = c''.val := by
    intro s' c''; cases s' <;> rfl
  have hfrom : fromSortIdx b.types.length syn.registry.length sSort = j :=
    fromSortIdx_toSortIdx b.types.length syn.registry.length j
  have hgcAt : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort (c.cast hlen)).val]? = some gc := by
    rw [hcexp, hfrom]; exact List.getElem?_eq_getElem hc_gen
  have hspec := genCtor_reads_spec P b syn bev hlay
    (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort (c.cast hlen)) gc hgcAt
  clear * - P b syn bev rs hlay j r rules ι sSort E₁ ρ₁ c hlen hidx_lt prCtorName hrl_ctor hrl_nf hrl_lvl hrl_has hgiCtor hgiNf hgiRhsEq prRhs hpr_rest hpr_nf hpr_lbl hgr1 hgrNf hspec gc hgcHead hc_gen hgenSorts hfrom hctorRows ctorNames hrowAt hrParamsEq rm

resume_proof blockOf_recursor_rules_parts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort (c.cast hlen)
    change (rules[c.val]'hidx_lt).nfields = _
    rw [hrl_nf, hgiNf, hpr_nf, hgrNf, hspec.1.1, ← hnf]

resume_proof blockOf_recursor_rules_parts := by
  have hj : j.val = s.val := by
    have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
    change fromSortIdx b.types.length syn.registry.length sSort = j at h1
    rw [hs] at h1; exact (congrArg Fin.val h1).symm
  have hlt : j.val < b.types.length := by rw [hj]; exact s.isLt
  have hc0 : c.val < (b.types[s]).ctors.length := by
    have := hc_gen; rw [(hgenSorts j).2.2.2.1, hj] at this
    rw [bev.dims_prim_ctors s]; exact this
  have hgcNm : gc.name = .name ((b.types[s]).ctors[c.val]'hc0).sig.name := by
    have h1 := hgcHead
    simp only [ctorHead, hlt, ↓reduceDIte] at h1
    have h2 : (b.types[j.val]'hlt).ctors[c.val]? = some ((b.types[s]).ctors[c.val]'hc0) := by
      simp [hj]
    rw [h2, Option.map_some] at h1
    exact Option.some.inj h1
  rw [hgr1, hgcNm] at hpr_lbl
  simp only [restoreMaps, Option.getD_none] at hpr_lbl
  clear * - P b syn bev rs hlay s c rule c' ρ₁ hlen hs rules hidx_lt hc0 hrl_ctor hgiCtor hpr_lbl

resume_proof blockOf_recursor_rules_parts := by
  have hcn : (rules[c.val]'hidx_lt).ctor = ((b.types[s]).ctors[c.val]'hc0).sig.name := by
    exact hrl_ctor.trans (hgiCtor.trans (GenHead.name.inj hpr_lbl))
  have hcf : ((c.cast hlen).cast (by rw [hs])) = (⟨c.val, hc0⟩ : Fin (b.types[s]).ctors.length) :=
    Fin.ext rfl
  change ρ₁.coord (rules[c.val]'hidx_lt).ctor = _
  rw [hcn, hcf]
  exact blockRoles_coord_ctor P b syn bev hlay s ⟨c.val, hc0⟩

resume_proof blockOf_recursor_rules_parts := by
  have hj : j.val = b.types.length + a.val := by
    have h1 := fromSortIdx_toSortIdx b.types.length syn.registry.length j
    change fromSortIdx b.types.length syn.registry.length sSort = j at h1
    rw [ha] at h1; exact (congrArg Fin.val h1).symm
  have hnotlt : ¬ j.val < b.types.length := by omega
  have hsub : j.val - b.types.length = a.val := by omega
  have haLt : a.val < syn.registry.length := a.isLt
  have hgcNm : gc.name = .privCtor a.val c.val := by
    have h1 := hgcHead
    simp only [ctorHead, hnotlt, ↓reduceDIte, hsub, haLt, ↓reduceIte] at h1
    exact Option.some.inj h1
  have hcAux : c.val < (bev.entry a).J.nctors (bev.entry a).sort := by
    have := hc_gen; rw [(hgenSorts j).2.2.2.1, hj] at this
    rw [bev.dims_aux_ctors a]; exact this
  obtain ⟨hcLen, hcoordAux, _⟩ :=
    auxTemplate_reads_ctor P b syn bev hlay ctorNames hctorRows a ⟨c.val, hcAux⟩
  rw [hgr1, hgcNm] at hpr_lbl
  simp only [restoreMaps, haLt, ↓reduceDIte, Fin.eta, List.getElem?_eq_getElem hcLen,
    Option.map_some, Option.getD_some] at hpr_lbl
  have hcn : (rules[c.val]'hidx_lt).ctor = (ctorNames a)[c.val]'hcLen := by
    exact hrl_ctor.trans (hgiCtor.trans (GenHead.name.inj hpr_lbl))
  change ρ₁.coord (rules[c.val]'hidx_lt).ctor = _
  rw [hcn]
  exact hcoordAux

finish_proof blockOf_recursor_rules_parts := by
  rw [hrParamsEq]
  refine orientedRuleRhs_of_generated P b syn bev hlay ctorNames j (c.cast hlen) hc_gen
    prRhs hpr_rest (rm.rules[c.val]'(by omega)).rhs (rules[c.val]'hidx_lt).rhs
    hgiRhsEq hrl_lvl fun t => ?_
  obtain ⟨rt, n, hrt, hrtN, hgetD, hmem⟩ := hrowAt t
  refine ⟨n, hgetD, ?_, fun ls hhas => ?_⟩
  · rw [← hrtN]; exact blockRoles_coord_recRow P b syn bev hlay t hrt
  · rw [hrl_has n ls hhas hmem, hrParamsEq]

/-- D6 at the installing step: the rules of the installed recursor row of member `j` are one per
constructor, in order, with the constructor's field count and coordinate and an oriented
right-hand side. -/
theorem blockOf_recursor_rules (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r)
    {np ni nm nmin : Nat} {rules : List Rule} {kf : Bool} {ind : Name}
    (hk : r.kind = .recursor np ni nm nmin rules kf ind) :
    let ι := blockSig P b syn bev
    let sSort := toSortIdx b.types.length syn.registry.length j
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let ρ₁ := blockRoles P b syn bev
    ∃ hlen : rules.length = ι.allNctors sSort,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors sSort) := c.cast hlen
        rule.nfields = ι.allCtorArity sSort c' ∧
        (∀ s (hs : sSort = .inl s),
          ρ₁.coord rule.ctor = some (.ctor .here s (c'.cast (by rw [hs])))) ∧
        (∀ a (ha : sSort = .inr a),
          let aux := (E₁.get .here).block.auxSorts a
          ρ₁.coord rule.ctor = some (.ctor aux.head aux.sort
            ((c'.cast (by rw [ha])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs ρ₁.coord .here (blockDecor P b syn bev) r.params sSort c' rule.rhs := by
  exact blockOf_recursor_rules_parts P b syn bev hlay j hr hk

end D6Local

/-! ### D6 along a provenance record, and the exported wrappers -/

section D6

open Metalean CategoryTheory Leap.EndStatement

theorem orientedRuleRhs_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : E₀.as ⟶ E₁.as)
    {coord₀ : Name → Option (RoleCoord (ζ := ζ₀))} {coord₁ : Name → Option (RoleCoord (ζ := ζ₁))}
    (hco : ∀ n rc, coord₀ n = some rc → coord₁ n = some (rc.map ext.sigs))
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {dec : IndBlockDecor E₀ η} {ps : List Name}
    {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)} {rhs : Term}
    (h : Model.OrientedRuleRhs coord₀ η dec ps idx c rhs) :
    Model.OrientedRuleRhs coord₁ (η.map ext.sigs) (dec.map ext) ps idx c rhs := by
  obtain ⟨doms, body, hp, h2⟩ := h
  refine ⟨doms, body, hp, ?_⟩
  revert h2
  generalize Term.appSpine body = sp
  obtain ⟨hd, args⟩ := sp
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun q => ?_⟩
  obtain ⟨ihNode, ihDoms, ihBody, recName, a1, a2, a3, a4⟩ := h4 q
  exact ⟨ihNode, ihDoms, ihBody, recName, a1, a2, hco _ _ a3, a4⟩

theorem auxSorts_get_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : E₀.as ⟶ E₁.as)
    {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (a : Fin ι.nnested) :
    (E₁.get (η.map ext.sigs)).block.auxSorts a = ((E₀.get η).block.auxSorts a).map ext.sigs := by
  rw [Leap.SessionTheory.block_map ext η]
  rfl

/-- D6: every recursor row of an installed block has one rule per constructor in order,
matching `nfields`, constructor coordinate, and `Model.OrientedRuleRhs`. -/
theorem InstalledBlock.recursor_rules_oriented {P : Pred} {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) {r : Row} (hr : r ∈ P.rows)
    {np ni nm nmin : Nat} {rules : List Rule} {kf : Bool} {ind : Name}
    (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec) :
    ∃ hlen : rules.length = ι.allNctors idx,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors idx) := c.cast hlen
        rule.nfields = ι.allCtorArity idx c' ∧
        (match (generalizing := false) hidx : idx with
         | .inl s => P.ρ.coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
         | .inr a =>
             let aux := (P.E.get η).block.auxSorts a
             P.ρ.coord rule.ctor = some (.ctor aux.head aux.sort
               ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs P.ρ.coord η dec r.params idx c' rule.rhs := by
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  obtain ⟨j, rfl⟩ : ∃ j, toSortIdx b.types.length syn.registry.length j = idx :=
    ⟨_, toSortIdx_fromSortIdx _ _ idx⟩
  have hlenRs : rs.length = b.types.length + totalCtorsT b + memberCountT b syn.registry :=
    layout.2.2.2.2.2.2.2.2.2.1
  have hpos : b.types.length + totalCtorsT b + j.val < rs.length := by
    have := j.isLt; simp only [memberCountT] at hlenRs this; omega
  have hr₀ : rs[b.types.length + totalCtorsT b + j.val]? = some (rs[b.types.length + totalCtorsT b + j.val]'hpos) :=
    List.getElem?_eq_getElem hpos
  have hco₀ := blockRoles_coord_recRow P₀ b syn bev layout j hr₀
  have hco₁ := roles.coord_mono _ _ hco₀
  have hnm : r.name = (rs[b.types.length + totalCtorsT b + j.val]'hpos).name :=
    P.ρ.coordInj r.name _ _ hc hco₁
  have hr₀P : rs[b.types.length + totalCtorsT b + j.val]'hpos ∈ P.rows :=
    rows_sub _ (List.mem_append_right _ (List.getElem_mem hpos))
  have hrr := row_eq_of_name_eq_nodup P.denotes.nodup hr hr₀P hnm
  subst hrr
  obtain ⟨hlen, hall⟩ := blockOf_recursor_rules P₀ b syn bev layout j hr₀ hk
  have hdec₁ := roles.indDecor_mono .here (blockDecor P₀ b syn bev) rfl
  rw [hdec] at hdec₁
  cases hdec₁
  refine ⟨hlen, fun c => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall c
  refine ⟨h1, ?_, orientedRuleRhs_map ext roles.coord_mono h4⟩
  split
  · rename_i s hs
    exact roles.coord_mono _ _ (h2 s hs)
  · rename_i a ha
    dsimp only
    rw [auxSorts_get_map ext .here a]
    exact roles.coord_mono _ _ (h3 a ha)

/-- A head with a decoration is not the private seed, so it has a provenance record. -/
theorem Pred.installed_of_indDecor {P : Pred} (hprov : P.Provenance) {ι : IndSig}
    {η : Head P.ζ (.inductive ι)} {dec : IndBlockDecor P.E η} (hdec : P.ρ.indDecor η = some dec) :
    Nonempty (InstalledBlock P η) := by
  apply hprov η
  intro hpos
  have hb := P.denotes.bound (.inductive ι) η
  simp only [RolesBound, hpos, ↓reduceIte] at hb
  rw [hdec] at hb
  cases hb

/-- Exported wrapper of D1 and D2: every safe `.former` row reports `nst = ι.nnested` and lists all
sorts of `η` in order. -/
theorem Provenance.former_extra {P : Pred} (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx} (hk : r.kind = .former np ni cs rec refl nst all res idx)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hc : P.ρ.coord r.name = some (.ind η s)) :
    nst = ι.nnested ∧
    ∃ hlen : all.length = ι.nsorts,
      ∀ s' : Fin all.length, P.ρ.coord all[s'] = some (.ind η (s'.cast hlen)) := by
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads r hr
  obtain ⟨ι', η', s', dec, hrcEq, hdec, _⟩ := hform np ni cs rec refl nst all res idx hk
  rw [hc, hrcEq] at hrc
  cases hrc
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  refine ⟨i.nested_count hr hk hc, ?_⟩
  obtain ⟨hlen, hsib⟩ := i.sibling_coords hr hk hc
  exact ⟨hlen, fun s'' => hsib (s''.cast hlen)⟩

/-- Exported wrapper of D6. -/
theorem Provenance.recursor_rules_oriented {P : Pred} (hprov : P.Provenance) {r : Row}
    (hr : r ∈ P.rows) {np ni nm nmin rules kf ind}
    (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec) :
    ∃ hlen : rules.length = ι.allNctors idx,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors idx) := c.cast hlen
        rule.nfields = ι.allCtorArity idx c' ∧
        (match (generalizing := false) hidx : idx with
         | .inl s => P.ρ.coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
         | .inr a =>
             let aux := (P.E.get η).block.auxSorts a
             P.ρ.coord rule.ctor = some (.ctor aux.head aux.sort
               ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs P.ρ.coord η dec r.params idx c' rule.rhs := by
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  exact i.recursor_rules_oriented hr hk hc hdec

theorem Inductive.recAllowed_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι)
    {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} (h : I.RecAllowed ls l) :
    (I.map pre).RecAllowed ls l := by
  have hlev : (I.map pre).level = I.level := rfl
  simpa only [Inductive.RecAllowed, Inductive.subsingleton_map, hlev] using h

/-- D7: every recursor row's public head specification `recrHeadSpecWithPerm` is well typed at the
row's own universe levels `ls` and motive level `l`. -/
theorem InstalledBlock.recursor_head_typed {P : Pred} {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) {r : Row} (_hr : r ∈ P.rows)
    {np ni nm nmin : Nat} {rules : List Rule} {kf : Bool} {ind : Name}
    (_hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (_hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec)
    (hps : r.params.length = if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :
    let ls : Fin ι.nlevels → Level r.params.length := fun j =>
      if hop : dec.onlyProp then
        .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
      else
        .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩
    let l : Level r.params.length :=
      if hop : dec.onlyProp then .zero
      else .param ⟨0, by simp [hop] at hps; omega⟩
    let H := recrHeadSpecWithPerm P.E η idx ls l dec
    P.E[.nil] ⊢ H.term : H.type := by
  intro ls l H
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  have hdec₁ := roles.indDecor_mono .here (blockDecor P₀ b syn bev) rfl
  rw [hdec] at hdec₁
  cases hdec₁
  apply recrHeadSpecWithPerm_term_hasType idx ls l _ P.wf
  · rw [Leap.SessionTheory.block_map ext .here]
    apply Inductive.recAllowed_map
    change ((blockOf P₀ b syn bev).map (.step .refl)).RecAllowed ls l
    apply Inductive.recAllowed_map
    apply blockOf_recAllowed P₀ b syn bev layout ls l
    intro hop
    have hop' : ((blockDecor P₀ b syn bev).map ext).onlyProp = true := hop
    simp only [l, hop', ↓reduceDIte]
  · intro t c
    exact Leap.SessionTheory.rowFieldExchange_map ext
      (blockOf_all_rowFieldExchange P₀ b syn bev layout t c)

/-- Exported wrapper of D7. -/
theorem Provenance.recursor_head_typed {P : Pred} (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni nm nmin rules kf ind} (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec)
    (hps : r.params.length = if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :
    let ls : Fin ι.nlevels → Level r.params.length := fun j =>
      if hop : dec.onlyProp then
        .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
      else
        .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩
    let l : Level r.params.length :=
      if hop : dec.onlyProp then .zero
      else .param ⟨0, by simp [hop] at hps; omega⟩
    let H := recrHeadSpecWithPerm P.E η idx ls l dec
    P.E[.nil] ⊢ H.term : H.type := by
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  exact i.recursor_head_typed hr hk hc hdec hps

end D6

end Model

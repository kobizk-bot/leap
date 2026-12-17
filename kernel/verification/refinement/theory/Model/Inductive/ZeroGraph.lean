module

public import Model.Inductive.CtorValid
public import Model.Inductive.RecRules
public import Model.Inductive.ReplaceAgree

/-!
# The zero graph and the assembly of nested support (milestone 1c §5, `zero-graph.md`)

Facts about the registry and its groups (`group_of_entry`), the sibling map of a group
(`sibEntry`), the rank of a group (`groupRank`), and the head the zero check treats as matched
(`matchedHead`).
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr ContainerAt)
open Leap.SessionTheory (ctxEquiv_refl)

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

/-! ### 2. Facts about the registry and its groups -/

/-- The container of an entry, read off its group. -/
theorem group_of_entry (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) :
    (gp.groupSibs (gp.groupOf a)).length = (bev.entry a).J.nsorts ∧
    gp.groupNested (gp.groupOf a) = (bev.entry a).J.nnested ∧
    ((bev.entry a).sort).val = (syn.registry[a]).key.containerSort := by
  obtain ⟨row, hrow, hnm, _, _, np, ni, cs, rec, refl, res, idx, hk, _, _⟩ := gp.entriesOK a
  have hcoord : P.ρ.coord row.name = some (.ind (bev.entry a).η (bev.entry a).sort) := by
    rw [hnm]; exact (bev.reads.2.2.2.2.2.1 a).1
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads row hrow
  obtain ⟨ι', η', s', dec, hrcEq, hdec, _⟩ := hform _ _ _ _ _ _ _ _ _ hk
  rw [hcoord, hrcEq] at hrc
  cases hrc
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  have hnst := i.nested_count hrow hk hcoord
  obtain ⟨hlen, hsib⟩ := i.sibling_coords hrow hk hcoord
  refine ⟨hlen, hnst, ?_⟩
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (gp.occ a)
  have h1 := hsib ⟨(syn.registry[a]).key.containerSort, hlen ▸ hlt⟩
  simp only [hget] at h1
  rw [← hnm, hcoord] at h1
  simp only [Option.some.injEq, RoleCoord.ind.injEq, heq_eq_eq, true_and] at h1
  exact congrArg Fin.val h1

/-! ### 3. The sibling map of a group and the rank -/

/-- The entry of `a`'s group at sibling sort `s₁`. -/
noncomputable def sibEntry (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) (s₁ : Fin (bev.entry a).J.nsorts) : Fin syn.registry.length :=
  Classical.choose (gp.complete (gp.groupOf a)
    (s₁.cast (group_of_entry P b syn bev hprov gp a).1.symm))

theorem sibEntry_spec (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) (s₁ : Fin (bev.entry a).J.nsorts) :
    gp.groupOf (sibEntry P b syn bev hprov gp a s₁) = gp.groupOf a ∧
      (syn.registry[sibEntry P b syn bev hprov gp a s₁]).key.containerSort = s₁.val :=
  Classical.choose_spec (gp.complete (gp.groupOf a)
    (s₁.cast (group_of_entry P b syn bev hprov gp a).1.symm))

/-- Two entries of one group at one container sort are the same entry. -/
theorem entry_eq_of_group_sort {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) {e₁ e₂ : Fin syn.registry.length}
    (hg : gp.groupOf e₁ = gp.groupOf e₂)
    (hs : (syn.registry[e₁]).key.containerSort = (syn.registry[e₂]).key.containerSort) :
    e₁ = e₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₁, hp₁⟩ := gp.entriesOK e₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₂, hp₂⟩ := gp.entriesOK e₂
  have hocc : (syn.registry[e₁]).key.containerOcc = (syn.registry[e₂]).key.containerOcc := by
    have h₁ := gp.occ e₁
    have h₂ := gp.occ e₂
    rw [hg, hs, h₂] at h₁
    exact (Option.some.inj h₁).symm
  have hkey : (syn.registry[e₁]).key = (syn.registry[e₂]).key := by
    rw [hg] at hl₁ hp₁
    cases hk₁ : (syn.registry[e₁]).key
    cases hk₂ : (syn.registry[e₂]).key
    rw [hk₁, hk₂] at hocc hs
    rw [hk₁] at hl₁ hp₁
    rw [hk₂] at hl₂ hp₂
    simp only at hocc hs hl₁ hp₁ hl₂ hp₂
    rw [hocc, hs, hl₁, hl₂, hp₁, hp₂]
  have hnd := registry_keys_nodup hlay
  apply Fin.ext
  have h := (List.Nodup.getElem_inj_iff hnd (i := e₁.val) (j := e₂.val)
    (hi := by simp) (hj := by simp)).mp (by simpa using hkey)
  exact h

theorem sibEntry_self (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (a : Fin syn.registry.length) :
    sibEntry P b syn bev hprov gp a (bev.entry a).sort = a := by
  obtain ⟨hg, hs⟩ := sibEntry_spec P b syn bev hprov gp a (bev.entry a).sort
  apply entry_eq_of_group_sort P b syn hlay gp hg
  rw [hs]
  exact (group_of_entry P b syn bev hprov gp a).2.2

/-- The rank of an entry: the position of its group. -/
def groupRank (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (a : Fin syn.registry.length) : Nat :=
  pos (gp.groupOf a)

/-! ### 5. The matched head of the zero check -/

/-- The head the zero check treats as matched at one field. -/
def matchedHead (gp : GroupPartition P.rows syn.registry) (g : Fin gp.ngroups) {n : Nat}
    (famAux : Fin n → Fin syn.registry.length) (tDom bDom : DExpr SessionHead) :
    Option SessionHead :=
  match DExpr.peeledHead tDom, DExpr.peeledHead bDom with
  | some (.name sib), some (.priv a') =>
      if ∃ (ha' : a' < syn.registry.length), gp.groupOf ⟨a', ha'⟩ = g ∧
          (gp.groupSibs g)[(syn.registry[a']).key.containerSort]? = some sib
      then some (.priv a') else none
  | some (.priv τ), some (.priv a') =>
      if ∃ hτ : τ < n, (famAux ⟨τ, hτ⟩).val = a' then some (.priv a') else none
  | _, _ => none

/-! ### N5′: a recursive exit to an auxiliary mentions it in the field's domain -/

section ExitMentions

variable {Hd : Type}

/-- `e` contains the head `h` as a constant or a projection owner. -/
def OpenTermH.MentionsHd (h : Hd) : OpenTermH Hd → Prop
  | .const hd _ => hd = h
  | .proj o _ s => o = h ∨ s.MentionsHd h
  | .app f a => f.MentionsHd h ∨ a.MentionsHd h
  | .lam t b | .pi t b => t.MentionsHd h ∨ b.MentionsHd h
  | .letE t v b => t.MentionsHd h ∨ v.MentionsHd h ∨ b.MentionsHd h
  | _ => False

theorem OpenTermH.mentionsHd_mapVars {h : Hd} {onB onF : Nat → Nat → OpenTermH Hd} :
    ∀ (e : OpenTermH Hd) (d : Nat), (e.mapVars onB onF d).MentionsHd h →
      e.MentionsHd h ∨ (∃ d' i, (onB d' i).MentionsHd h) ∨ (∃ d' x, (onF d' x).MentionsHd h)
  | .bound i, d, hm => Or.inr (Or.inl ⟨d, i, hm⟩)
  | .free x, d, hm => Or.inr (Or.inr ⟨d, x, hm⟩)
  | .sort _, _, hm => hm.elim
  | .const _ _, _, hm => Or.inl hm
  | .natLit _, _, hm => hm.elim
  | .strLit _, _, hm => hm.elim
  | .app f a, d, hm => by
    rcases hm with hm | hm
    · rcases OpenTermH.mentionsHd_mapVars f d hm with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1
    · rcases OpenTermH.mentionsHd_mapVars a d hm with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  | .lam t b, d, hm | .pi t b, d, hm => by
    rcases hm with hm | hm
    · rcases OpenTermH.mentionsHd_mapVars t d hm with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1
    · rcases OpenTermH.mentionsHd_mapVars b (d + 1) hm with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  | .letE t v b, d, hm => by
    rcases hm with hm | hm | hm
    · rcases OpenTermH.mentionsHd_mapVars t d hm with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1
    · rcases OpenTermH.mentionsHd_mapVars v d hm with h1 | h1
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr h1
    · rcases OpenTermH.mentionsHd_mapVars b (d + 1) hm with h1 | h1
      · exact Or.inl (Or.inr (Or.inr h1))
      · exact Or.inr h1
  | .proj o i s, d, hm => by
    rcases hm with hm | hm
    · exact Or.inl (Or.inl hm)
    · rcases OpenTermH.mentionsHd_mapVars s d hm with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1

theorem OpenTermH.mentionsHd_shift {h : Hd} {v : OpenTermH Hd} {n : Nat}
    (hm : (v.shift n).MentionsHd h) : v.MentionsHd h := by
  rcases OpenTermH.mentionsHd_mapVars v 0 hm with h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
  · exact h1
  · exact h1.elim
  · exact h1.elim

theorem OpenTermH.mentionsHd_substOne {h : Hd} {body v : OpenTermH Hd} {d : Nat}
    (hm : (body.substOne v d).MentionsHd h) : body.MentionsHd h ∨ v.MentionsHd h := by
  rcases OpenTermH.mentionsHd_mapVars body d hm with h1 | ⟨d', i, h1⟩ | ⟨_, _, h1⟩
  · exact Or.inl h1
  · right
    split at h1
    · exact h1.elim
    · split at h1
      · exact OpenTermH.mentionsHd_shift h1
      · exact h1.elim
  · exact h1.elim

theorem OpenTermH.mentionsHd_abstractAt {h : Hd} {e : OpenTermH Hd} {x d : Nat}
    (hm : e.MentionsHd h) : (e.abstractAt x d).MentionsHd h := by
  induction e generalizing d with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => exact hm.elim
  | const _ _ => exact hm
  | app f a ihf iha => rcases hm with hm | hm; exacts [Or.inl (ihf hm), Or.inr (iha hm)]
  | lam t b iht ihb => rcases hm with hm | hm; exacts [Or.inl (iht hm), Or.inr (ihb hm)]
  | pi t b iht ihb => rcases hm with hm | hm; exacts [Or.inl (iht hm), Or.inr (ihb hm)]
  | letE t v b iht ihv ihb =>
    rcases hm with hm | hm | hm
    exacts [Or.inl (iht hm), Or.inr (Or.inl (ihv hm)), Or.inr (Or.inr (ihb hm))]
  | proj o i s ihs => rcases hm with hm | hm; exacts [Or.inl hm, Or.inr (ihs hm)]

theorem OpenTermH.mentionsHd_apps {h : Hd} :
    ∀ (xs : List (OpenTermH Hd)) (f : OpenTermH Hd), (f.apps xs).MentionsHd h →
      f.MentionsHd h ∨ ∃ x ∈ xs, x.MentionsHd h
  | [], f, hm => Or.inl hm
  | x :: xs, f, hm => by
    rcases OpenTermH.mentionsHd_apps xs (.app f x) hm with (h1 | h1) | ⟨y, hy, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨x, by simp, h1⟩
    · exact Or.inr ⟨y, by simp [hy], h1⟩

theorem OpenTermH.apps_spine : ∀ (e : OpenTermH Hd), e = e.spine.1.apps e.spine.2
  | .app f a => by
    have ih := OpenTermH.apps_spine f
    simp only [OpenTermH.spine, OpenTermH.apps, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (OpenTermH.app · a) ih
  | .bound _ | .free _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .strLit _ => rfl

theorem OpenTermH.mentionsHd_apps_of {h : Hd} :
    ∀ (xs : List (OpenTermH Hd)) (f : OpenTermH Hd),
      (f.MentionsHd h ∨ ∃ x ∈ xs, x.MentionsHd h) → (f.apps xs).MentionsHd h
  | [], f, hm => by
    rcases hm with hm | ⟨x, hx, _⟩
    · exact hm
    · cases hx
  | x :: xs, f, hm => by
    apply OpenTermH.mentionsHd_apps_of xs (.app f x)
    rcases hm with hm | ⟨y, hy, hm⟩
    · exact Or.inl (Or.inl hm)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl (Or.inr hm)
      · exact Or.inr ⟨y, hy, hm⟩

theorem OpenTermH.mentionsHd_of_spine {h : Hd} {e : OpenTermH Hd}
    (hm : e.spine.1.MentionsHd h ∨ ∃ x ∈ e.spine.2, x.MentionsHd h) : e.MentionsHd h := by
  rw [OpenTermH.apps_spine e]
  exact OpenTermH.mentionsHd_apps_of _ _ hm

theorem OpenTermH.mentionsHd_of_lvlMapEq {h : Hd} {e e' : OpenTermH Hd}
    (hl : OpenTermH.LvlMapEq e e') (hm : e'.MentionsHd h) : e.MentionsHd h := by
  induction hl with
  | bound | free | sort _ | natLit | strLit => exact hm
  | const _ => exact hm
  | app _ _ ihf iha => rcases hm with hm | hm; exacts [Or.inl (ihf hm), Or.inr (iha hm)]
  | lam _ _ iht ihb => rcases hm with hm | hm; exacts [Or.inl (iht hm), Or.inr (ihb hm)]
  | pi _ _ iht ihb => rcases hm with hm | hm; exacts [Or.inl (iht hm), Or.inr (ihb hm)]
  | letE _ _ _ iht ihv ihb =>
    rcases hm with hm | hm | hm
    exacts [Or.inl (iht hm), Or.inr (Or.inl (ihv hm)), Or.inr (Or.inr (ihb hm))]
  | proj _ ihs => rcases hm with hm | hm; exacts [Or.inl hm, Or.inr (ihs hm)]

theorem OpenTermH.mentionsHd_substLevels {h : Hd} {ps : List Name} {us : List ULevel} :
    ∀ {e : OpenTermH Hd}, (e.substLevels ps us).MentionsHd h → e.MentionsHd h
  | .bound _, hm | .free _, hm | .sort _, hm | .natLit _, hm | .strLit _, hm => hm.elim
  | .const _ _, hm => hm
  | .app f a, hm => by
    rcases hm with hm | hm
    exacts [Or.inl (OpenTermH.mentionsHd_substLevels hm), Or.inr (OpenTermH.mentionsHd_substLevels hm)]
  | .lam t b, hm | .pi t b, hm => by
    rcases hm with hm | hm
    exacts [Or.inl (OpenTermH.mentionsHd_substLevels hm), Or.inr (OpenTermH.mentionsHd_substLevels hm)]
  | .letE t v b, hm => by
    rcases hm with hm | hm | hm
    exacts [Or.inl (OpenTermH.mentionsHd_substLevels hm),
      Or.inr (Or.inl (OpenTermH.mentionsHd_substLevels hm)),
      Or.inr (Or.inr (OpenTermH.mentionsHd_substLevels hm))]
  | .proj o i s, hm => by
    rcases hm with hm | hm
    exacts [Or.inl hm, Or.inr (OpenTermH.mentionsHd_substLevels hm)]

theorem Term.toOpen_not_mentions_priv (a : Nat) :
    ∀ (t : Term), ¬ t.toOpen.MentionsHd (.priv a)
  | .bound _, hm | .free _, hm | .sort _, hm | .natLit _, hm | .strLit _, hm => hm
  | .const _ _, hm => by cases hm
  | .app f x, hm => by
    rcases hm with hm | hm
    exacts [Term.toOpen_not_mentions_priv a f hm, Term.toOpen_not_mentions_priv a x hm]
  | .lam t b, hm | .pi t b, hm => by
    rcases hm with hm | hm
    exacts [Term.toOpen_not_mentions_priv a t hm, Term.toOpen_not_mentions_priv a b hm]
  | .letE t v b, hm => by
    rcases hm with hm | hm | hm
    exacts [Term.toOpen_not_mentions_priv a t hm, Term.toOpen_not_mentions_priv a v hm,
      Term.toOpen_not_mentions_priv a b hm]
  | .proj o i s, hm => by
    rcases hm with hm | hm
    · cases hm
    · exact Term.toOpen_not_mentions_priv a s hm

/-- A private head at the end of a field walk was already in the walked term. -/
theorem mentions_priv_of_fieldWalk {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {x z : OpenTerm} {bs : List OpenBinderT} (a : Nat)
    (hw : FieldWalkT rows₀ Avoid Indep unary binary x bs z)
    (hz : z.MentionsHd (.priv a)) : x.MentionsHd (.priv a) := by
  induction hw with
  | done => exact hz
  | expose hexp _ ih =>
    rename_i x y _ _
    have hy := ih hz
    rcases hexp with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
        ⟨n, us, rest, r, v, hdef, V', hsp, _, _, _, _, _, _, hlv, rfl⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · rcases OpenTermH.mentionsHd_substOne h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨v, by simp, h2⟩
      · exact Or.inr ⟨y, by simp [hy], h1⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · rcases OpenTermH.mentionsHd_substOne h1 with h2 | h2
        · exact Or.inl (Or.inr (Or.inr h2))
        · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inr ⟨y, hy, h1⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · exact absurd (OpenTermH.mentionsHd_substLevels (OpenTermH.mentionsHd_of_lvlMapEq hlv h1))
          (Term.toOpen_not_mentions_priv a v)
      · exact Or.inr ⟨y, hy, h1⟩
  | peel _ _ _ _ ih =>
    rcases OpenTermH.mentionsHd_substOne (ih hz) with h1 | h1
    · exact Or.inr h1
    · exact h1.elim

/-- The `k`-th leading `Π` domain of an open tree. -/
def OpenTermH.piDomAt : OpenTermH Hd → Nat → Option (OpenTermH Hd)
  | .pi d _, 0 => some d
  | .pi _ b, k + 1 => OpenTermH.piDomAt b k
  | _, _ => none

theorem OpenTermH.piDomAt_abstractAt (x : Nat) :
    ∀ (k : Nat) (e : OpenTermH Hd) (d : Nat),
      (e.abstractAt x d).piDomAt k = (e.piDomAt k).map (·.abstractAt x (d + k))
  | 0, .pi A B, d => rfl
  | k + 1, .pi A B, d => by
    rw [OpenTermH.abstractAt_pi]
    simp only [OpenTermH.piDomAt]
    rw [OpenTermH.piDomAt_abstractAt x k B (d + 1)]
    congr 2; funext y; congr 1; omega
  | _, .bound _, _ | _, .sort _, _ | _, .const _ _, _ | _, .app _ _, _ | _, .lam _ _, _
  | _, .letE _ _ _, _ | _, .proj _ _ _, _ | _, .natLit _, _ | _, .strLit _, _ => by
    cases ‹Nat› <;> rfl
  | k, .free y, d => by
    simp only [OpenTermH.abstractAt_free]
    split <;> cases k <;> rfl

/-- A head mentioned in a binder's domain is mentioned in that domain of the `Π` telescope. -/
theorem OpenTermH.piDomAt_bindRaw_mentions {h : Hd} :
    ∀ (bs : List (OpenBinderH Hd)) (body : OpenTermH Hd) (k : Nat) (hk : k < bs.length),
      (bs[k]'hk).2.MentionsHd h →
      ∃ D, (OpenTermH.bindRaw false bs body).piDomAt k = some D ∧ D.MentionsHd h
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | (x, A) :: bs, body, 0, _, hm => ⟨A, rfl, hm⟩
  | (x, A) :: bs, body, k + 1, hk, hm => by
    obtain ⟨D, hD, hDm⟩ := OpenTermH.piDomAt_bindRaw_mentions bs body k (by simpa using hk) hm
    refine ⟨D.abstractAt x (0 + k), ?_, OpenTermH.mentionsHd_abstractAt hDm⟩
    change ((OpenTermH.bindRaw false bs body).abstractAt x 0).piDomAt k = _
    rw [OpenTermH.piDomAt_abstractAt, hD]
    rfl

end ExitMentions

section ExitMentionsDExpr

theorem toClosedDExpr_mentions {h : SessionHead} :
    ∀ {e : OpenTerm} {r : DExpr SessionHead}, OpenTerm.toClosedDExpr e = some r →
      e.MentionsHd h → r.Mentions (fun hd => hd = h) (fun _ _ => False)
  | .const _ _, r, he, hm => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at he; subst he; exact hm
  | .app f a, r, he, hm => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rf, hf, ra, ha, rfl⟩ := he
    rcases hm with hm | hm
    exacts [Or.inl (toClosedDExpr_mentions hf hm), Or.inr (toClosedDExpr_mentions ha hm)]
  | .lam t b, r, he, hm => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rt, ht, rb, hb, rfl⟩ := he
    rcases hm with hm | hm
    exacts [Or.inl (toClosedDExpr_mentions ht hm), Or.inr (toClosedDExpr_mentions hb hm)]
  | .pi t b, r, he, hm => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rt, ht, rb, hb, rfl⟩ := he
    rcases hm with hm | hm
    exacts [Or.inl (toClosedDExpr_mentions ht hm), Or.inr (toClosedDExpr_mentions hb hm)]
  | .letE t v b, r, he, hm => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rt, ht, rv, hv, rb, hb, rfl⟩ := he
    rcases hm with hm | hm | hm
    exacts [Or.inl (toClosedDExpr_mentions ht hm), Or.inr (Or.inl (toClosedDExpr_mentions hv hm)),
      Or.inr (Or.inr (toClosedDExpr_mentions hb hm))]
  | .proj o i s, r, he, hm => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rs, hs, rfl⟩ := he
    rcases hm with hm | hm
    exacts [Or.inl hm, Or.inr (toClosedDExpr_mentions hs hm)]
  | .bound _, _, _, hm | .free _, _, _, hm | .sort _, _, _, hm | .natLit _, _, _, hm
  | .strLit _, _, _, hm => hm.elim

theorem toClosedDExpr_piDomAt :
    ∀ (k : Nat) {e : OpenTerm} {r : DExpr SessionHead} {D : OpenTerm},
      OpenTerm.toClosedDExpr e = some r → e.piDomAt k = some D →
      ∃ D', DExpr.piDomainAt r k = some D' ∧ OpenTerm.toClosedDExpr D = some D'
  | k, .pi t b, r, D, he, hD => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rt, ht, rb, hb, rfl⟩ := he
    cases k with
    | zero =>
      simp only [OpenTermH.piDomAt, Option.some.injEq] at hD; subst hD
      exact ⟨rt, rfl, ht⟩
    | succ k => exact toClosedDExpr_piDomAt k hb hD
  | k, .bound _, _, _, _, hD | k, .free _, _, _, _, hD | k, .sort _, _, _, _, hD
  | k, .const _ _, _, _, _, hD | k, .app _ _, _, _, _, hD | k, .lam _ _, _, _, _, hD
  | k, .letE _ _ _, _, _, _, hD | k, .proj _ _ _, _, _, _, hD | k, .natLit _, _, _, _, hD
  | k, .strLit _, _, _, _, hD => by cases k <;> simp [OpenTermH.piDomAt] at hD

theorem DExpr.piDomainAt_peelPis :
    ∀ (n : Nat) {r body : DExpr SessionHead} (k : Nat), DExpr.peelPis n r = some body →
      DExpr.piDomainAt r (n + k) = DExpr.piDomainAt body k
  | 0, r, body, k, h => by simp only [DExpr.peelPis, Option.some.injEq] at h; subst h; simp
  | n + 1, .pi d b, body, k, h => by
    simp only [DExpr.peelPis] at h
    rw [show n + 1 + k = (n + k) + 1 by omega]
    exact DExpr.piDomainAt_peelPis n k h
  | n + 1, .bound _, _, _, h | n + 1, .sort _, _, _, h | n + 1, .const _ _, _, _, h
  | n + 1, .app _ _, _, _, h | n + 1, .lam _ _, _, _, h | n + 1, .letE _ _ _, _, _, h
  | n + 1, .proj _ _ _, _, _, h | n + 1, .natLit _, _, _, h | n + 1, .strLit _, _, _, h => by
    simp [DExpr.peelPis] at h

variable {P b syn bev} in
/-- N5′: a recursive exit to an auxiliary mentions it in that field's domain of the expanded
constructor. -/
theorem exit_mentions_priv {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {a : Fin syn.registry.length}
    {c : Fin (ctorsOfT syn.outss (Fin.natAdd b.types.length a : Fin (memberCountT b syn.registry)).val)}
    {g : Fin (syn.fields (Fin.natAdd b.types.length a) c).length}
    {a' : Fin syn.registry.length} {idx : List OpenTerm}
    (h : syn.exits (Fin.natAdd b.types.length a) c g = .recursive (.inr a') idx) :
    ∃ ct dom, (syn.outss[b.types.length + a.val]?.bind (·[c.val]?)) = some ct ∧
      DExpr.piDomainAt ct g.val = some dom ∧
      dom.Mentions (fun hd => hd = .priv a'.val) (fun _ _ => False) := by
  let j : Fin (memberCountT b syn.registry) := Fin.natAdd b.types.length a
  have hwalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c g
  obtain ⟨hfw, hexit, _, _⟩ := hwalk
  rw [h] at hexit
  obtain ⟨hd, hmem, hsp, _, _⟩ := hexit
  have hhd : hd = .priv a'.val := by
    have hnlt : ¬ b.types.length + a'.val < b.types.length := by omega
    simp only [memberHeadT, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left, a'.isLt, ↓reduceIte,
      Option.some.injEq] at hmem
    exact hmem.symm
  have hz : (syn.tails j c g).MentionsHd (SessionHead.priv a'.val) := by
    apply OpenTermH.mentionsHd_of_spine
    rw [hsp, hhd]
    exact Or.inl rfl
  have hfield := mentions_priv_of_fieldWalk a'.val hfw hz
  obtain ⟨hpm, hroot, _, _, _, _, _, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have hne : syn.registry ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  obtain ⟨r, body, hr, hpeel, hbody⟩ := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c).2 hne
  have hPlen : (syn.ctorParams j c).length = b.params := by
    have := congrArg List.length hpm
    simp only [List.length_map] at this
    rw [this]; exact hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbs : (syn.ctorParams j c ++ syn.fields j c)[b.params + g.val]'(by
      simp only [List.length_append, hPlen]; exact Nat.add_lt_add_left g.isLt _) = (syn.fields j c)[g] := by
    rw [List.getElem_append_right (by omega)]
    simp [hPlen]
  obtain ⟨D, hD, hDm⟩ := OpenTermH.piDomAt_bindRaw_mentions (syn.ctorParams j c ++ syn.fields j c)
    (syn.ret j c) (b.params + g.val) (by simp only [List.length_append, hPlen]; exact Nat.add_lt_add_left g.isLt _)
    (by rw [hbs]; exact hfield)
  rw [OpenTermH.bindRaw_append, ← hroot] at hD
  obtain ⟨D', hD', hDD'⟩ := toClosedDExpr_piDomAt _ hr hD
  rw [DExpr.piDomainAt_peelPis _ _ hpeel] at hD'
  exact ⟨body, D', hbody, hD', toClosedDExpr_mentions hDD' hDm⟩

end ExitMentionsDExpr

/-! ### 7. Assembly: zero capability -/

/-- The closed level of value `n`. -/
def natLevel : Nat → Level 0
  | 0 => .zero
  | n + 1 => (natLevel n).succ

theorem natLevel_eval (n : Nat) : (natLevel n).eval ![] = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natLevel, Level.eval_succ, ih]

/-- The block's level can vanish exactly when its written result level can. -/
theorem zero_capable_iff :
    (∃ ls : Fin (blockSig P b syn bev).nlevels → Level 0,
        (blockOf P b syn bev).level{ls}.eval ![] = 0) ↔
      ∃ φ, syn.resultLevel.eval φ = 0 := by
  have hden : ULevel.Denotes syn.universes syn.resultLevel (blockOf P b syn bev).level :=
    bev.reads.1.2.1
  have hnd := bev.universes_nodup
  constructor
  · rintro ⟨ls, hls⟩
    let ν : Param syn.universes.length → Nat := fun i => (ls i).eval ![]
    let φ : Name → Nat := fun n =>
      match syn.universes.idxOf? n with
      | some idx => if h : idx < syn.universes.length then ν ⟨idx, h⟩ else 0
      | none => 0
    have hφ : ∀ i : Param syn.universes.length, φ syn.universes[i] = ν i := by
      intro i
      have hidx : syn.universes.idxOf? syn.universes[i] = some i.val := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨i.isLt, rfl, fun j hj => ?_⟩
        intro hEq
        have hEq' : syn.universes[j] = syn.universes[i] := by simpa using hEq
        exact Nat.ne_of_lt hj ((List.Nodup.getElem_inj_iff hnd).mp hEq')
      simp only [φ, hidx, i.isLt, ↓reduceDIte]
    refine ⟨φ, ?_⟩
    rw [ulevel_denotes_eval hden ν φ hφ]
    rw [Level.eval_inst] at hls
    exact hls
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i => natLevel (φ syn.universes[i]), ?_⟩
    rw [Level.eval_inst]
    have h := ulevel_denotes_eval hden (fun i => φ syn.universes[i]) φ (fun _ => rfl)
    rw [hφ] at h
    have hfun : (Level.eval ![] ∘ fun i : Param syn.universes.length => natLevel (φ syn.universes[i])) =
        fun i => φ syn.universes[i] := by
      funext i; simp [natLevel_eval]
    change Level.eval (Level.eval ![] ∘ fun i : Param syn.universes.length => natLevel (φ syn.universes[i]))
      (blockOf P b syn bev).level = 0
    rw [hfun]; exact h.symm

/-! ### Sibling lists of installed formers -/

section Siblings

variable {P}

/-- A former row of `P` lists the sorts of its block in order. -/
theorem former_coords (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx}
    (hk : r.kind = .former np ni cs rec refl nst all res idx) :
    ∃ (ι : IndSig) (η : Head P.ζ (.inductive ι)) (hlen : all.length = ι.nsorts),
      ∀ j : Fin ι.nsorts, P.ρ.coord (all[j.val]'(by rw [hlen]; exact j.isLt)) = some (.ind η j) := by
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads r hr
  obtain ⟨ι, η, s, dec, hrcEq, hdec, _⟩ := hform np ni cs rec refl nst all res idx hk
  rw [hrcEq] at hrc
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  obtain ⟨hlen, hsib⟩ := i.sibling_coords hr hk hrc
  exact ⟨ι, η, hlen, hsib⟩

theorem former_all_nodup (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx}
    (hk : r.kind = .former np ni cs rec refl nst all res idx) : all.Nodup := by
  obtain ⟨ι, η, hlen, hco⟩ := former_coords hprov hr hk
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have h1 := hco ⟨i.val, hlen ▸ i.isLt⟩
  have h2 := hco ⟨j.val, hlen ▸ j.isLt⟩
  simp only at h1 h2 hij
  rw [hij] at h1
  rw [h1] at h2
  simp only [Option.some.injEq, RoleCoord.ind.injEq, heq_eq_eq, true_and] at h2
  exact Fin.ext (by simpa using congrArg Fin.val h2)

/-- Two former rows whose sibling lists share an entry at one position have the same list. -/
theorem former_all_unique (hprov : P.Provenance) {r₁ r₂ : Row} (hr₁ : r₁ ∈ P.rows) (hr₂ : r₂ ∈ P.rows)
    {np₁ ni₁ cs₁ rec₁ refl₁ nst₁ all₁ res₁ idx₁ np₂ ni₂ cs₂ rec₂ refl₂ nst₂ all₂ res₂ idx₂}
    (hk₁ : r₁.kind = .former np₁ ni₁ cs₁ rec₁ refl₁ nst₁ all₁ res₁ idx₁)
    (hk₂ : r₂.kind = .former np₂ ni₂ cs₂ rec₂ refl₂ nst₂ all₂ res₂ idx₂)
    (j : Nat) (h : ∃ h2, all₁[j]? = some (all₂[j]'h2)) : all₁ = all₂ := by
  obtain ⟨ι₁, η₁, hlen₁, hco₁⟩ := former_coords hprov hr₁ hk₁
  obtain ⟨ι₂, η₂, hlen₂, hco₂⟩ := former_coords hprov hr₂ hk₂
  obtain ⟨hj₂, hj⟩ := h
  obtain ⟨hj₁, hget⟩ := List.getElem?_eq_some_iff.mp hj
  have c₁ := hco₁ ⟨j, hlen₁ ▸ hj₁⟩
  have c₂ := hco₂ ⟨j, hlen₂ ▸ hj₂⟩
  simp only at c₁ c₂
  rw [hget, c₂] at c₁
  simp only [Option.some.injEq] at c₁
  cases c₁
  apply List.ext_getElem (by rw [hlen₁, hlen₂])
  intro i hi₁ hi₂
  have d₁ := hco₁ ⟨i, hlen₁ ▸ hi₁⟩
  have d₂ := hco₂ ⟨i, hlen₂ ▸ hi₂⟩
  exact P.ρ.coordInj _ _ _ d₁ d₂

end Siblings

/-! ### The installing step of a container, read from `P` -/

section InstalledTemplate

variable {P}

/-- The installing step's type names carry the block's sort coordinates in `P`. -/
theorem installed_type_coords {ι : IndSig} {η : Head P.ζ (.inductive ι)} (i : InstalledBlock P η)
    (s : Fin ι.nsorts) :
    ∃ h : s.val < i.b.types.length, P.ρ.coord ((i.b.types[s.val]'h).sig.name) = some (.ind η s) := by
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  refine ⟨s.isLt, ?_⟩
  have h := roles.coord_mono _ _ (blockRoles_coord_former P₀ b syn bev layout s)
  simpa [RoleCoord.map] using h

/-- A sibling list carrying the sort coordinates of an installed block is its type names. -/
theorem installed_sibs {ι : IndSig} {η : Head P.ζ (.inductive ι)} (i : InstalledBlock P η)
    {sibs : List Name} (hlen : sibs.length = ι.nsorts)
    (hco : ∀ j : Fin ι.nsorts, P.ρ.coord (sibs[j.val]'(by rw [hlen]; exact j.isLt)) = some (.ind η j)) :
    sibs = i.b.types.map (·.sig.name) := by
  have hlen' : i.b.types.length = ι.nsorts := by
    rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩; rfl
  apply List.ext_getElem (by rw [hlen, List.length_map, hlen'])
  intro k hk₁ hk₂
  obtain ⟨h, hc⟩ := installed_type_coords i ⟨k, by omega⟩
  rw [List.getElem_map]
  exact P.ρ.coordInj _ _ _ (hco ⟨k, by omega⟩) hc

/-- The zero check's pinned template rows at an installed container are the installing step's:
the same parameter count, universe names and seeds. -/
theorem installed_template {ι : IndSig} {η : Head P.ζ (.inductive ι)} (i : InstalledBlock P η)
    {sibs : List Name} (hsibs : sibs = i.b.types.map (·.sig.name)) {nst : Nat}
    {tSeeds : List (List (DExpr SessionHead))} {tParams : Nat} {tLevels : List Name}
    (hlen : tSeeds.length = sibs.length)
    (hpin : ∀ s : Fin sibs.length,
      ∃ rf ∈ P.rows, rf.name = sibs[s] ∧ rf.params = tLevels ∧
        rf.unsafeFlag = false ∧ rf.partialFlag = false ∧
        ∃ ni cs rec refl res idx,
          rf.kind = .former tParams ni cs rec refl nst sibs res idx ∧
          List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
            ∃ rc ∈ P.rows, rc.name = cn ∧ rc.params = tLevels ∧
              rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
              ∃ nf, rc.kind = .ctor sibs[s] tParams nf ∧
              (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
            cs (tSeeds[s.val]'(by omega))) :
    tParams = i.b.params ∧ tLevels = i.syn.universes ∧ tSeeds = i.syn.seeds := by
  have hnd := P.denotes.nodup
  have hlay := i.layout
  have hsub := i.rows_sub
  have hne : i.b.types ≠ [] := hlay.1
  have hall := hlay.2.1
  have hformRs := hlay.2.2.2.2.2.2.2.2.2.2.1
  have hctorRs := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hseedsF := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hslen : sibs.length = i.b.types.length := by rw [hsibs, List.length_map]
  -- the pinned former at sort `s` is the installing step's former row
  have hformer : ∀ s : Fin sibs.length, ∃ rf ∈ P.rows, rf.params = tLevels ∧
      ∃ ni cs rec refl res idx, rf.kind = .former tParams ni cs rec refl nst sibs res idx ∧
      ∃ (r : Row), r ∈ P.rows ∧ rf = r ∧
        SigEq (i.b.types[s.val]'(by omega)).sig r ∧ ∃ idxL,
          r.kind = .former i.b.params (i.b.types[s.val]'(by omega)).indices
            ((i.b.types[s.val]'(by omega)).ctors.map (·.sig.name)) i.syn.recursive i.syn.reflexive
            i.syn.registry.length (i.b.types.map (·.sig.name)) i.syn.resultLevel idxL := by
    intro s
    obtain ⟨rf, hrf, hrfn, hrfp, _, _, ni, cs, rec, refl, res, idx, hrfk, _⟩ := hpin s
    obtain ⟨r, hr, hsig, idxL, _, hrk⟩ := hformRs ⟨s.val, by omega⟩
    have hrP : r ∈ P.rows := hsub r (List.mem_append_right _ (List.mem_of_getElem? hr))
    have hnm : rf.name = r.name := by
      rw [hrfn, ← hsig.1]; simp [hsibs]
    exact ⟨rf, hrf, hrfp, ni, cs, rec, refl, res, idx, hrfk, r, hrP,
      row_eq_of_name_eq_nodup hnd hrf hrP hnm, hsig, idxL, hrk⟩
  have h0 : 0 < sibs.length := by rw [hslen]; exact List.length_pos_of_ne_nil hne
  obtain ⟨rf₀, _, hrfp₀, ni₀, cs₀, rec₀, refl₀, res₀, idx₀, hrfk₀, r₀, _, rfl, hsig₀, idxL₀, hrk₀⟩ :=
    hformer ⟨0, h0⟩
  rw [hrfk₀] at hrk₀
  simp only [Kind.former.injEq] at hrk₀
  have hP : tParams = i.b.params := hrk₀.1
  have hL : tLevels = i.syn.universes := by
    rw [← hrfp₀, ← hsig₀.2.1]
    exact (hall _ (List.getElem_mem _)).2.1
  refine ⟨hP, hL, ?_⟩
  subst hP hL
  apply List.ext_getElem (by rw [hlen, hslen, ← hseedsF.length_eq])
  intro s hs₁ hs₂
  have hsS : s < sibs.length := by omega
  obtain ⟨rf, _, _, ni, cs, rec, refl, res, idx, hrfk, r, _, rfl, hsig, idxL, hrk⟩ := hformer ⟨s, hsS⟩
  rw [hrfk] at hrk
  simp only [Kind.former.injEq] at hrk
  obtain ⟨-, -, hcs, -⟩ := hrk
  obtain ⟨rf', _, _, _, _, _, ni', cs', rec', refl', res', idx', hrfk', hF⟩ := hpin ⟨s, hsS⟩
  have hrr : rf' = rf := by
    apply row_eq_of_name_eq_nodup hnd ‹rf' ∈ P.rows› ‹rf ∈ P.rows›
    rw [‹rf'.name = sibs[s]›]
    rw [← hsig.1]; simp [hsibs]
  subst hrr
  rw [hrfk] at hrfk'
  simp only [Kind.former.injEq] at hrfk'
  obtain ⟨-, -, hcs', -⟩ := hrfk'
  subst hcs'
  have hIS := List.forall₂_iff_get.mp hseedsF
  have hIS' := List.Forall₂.getElem hseedsF s (by omega) hs₂
  apply List.ext_getElem (by rw [← hF.length_eq, ← hIS'.length_eq, hcs, List.length_map])
  intro k hk₁ hk₂
  have hkc : k < (i.b.types[s]'(by omega)).ctors.length := by rw [hIS'.length_eq]; exact hk₂
  obtain ⟨rc, hrc, hrcn, _, _, _, nf, _, hseed⟩ :=
    List.Forall₂.getElem hF k (by rw [hF.length_eq]; exact hk₁) hk₁
  have hseedI := List.Forall₂.getElem hIS' k hkc hk₂
  obtain ⟨⟨t, c⟩, hmem, hcsig, hck⟩ : ∃ ic ∈ i.b.types.flatMap (fun t => t.ctors.map (t, ·)),
      SigEq ic.2.sig rc ∧ ic.2 = (i.b.types[s]'(by omega)).ctors[k]'hkc := by
    have hcmem : ((i.b.types[s]'(by omega)), (i.b.types[s]'(by omega)).ctors[k]'hkc) ∈
        i.b.types.flatMap (fun t => t.ctors.map (t, ·)) := by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl⟩
    obtain ⟨rc', hrc', hsig', _⟩ := List.Forall₂.mem_left hctorRs hcmem
    have hrc'P : rc' ∈ P.rows := hsub rc' (List.mem_append_right _
      (List.mem_of_mem_drop (List.mem_of_mem_take hrc')))
    have hrcn' : rc.name = ((i.b.types[s]'(by omega)).ctors[k]'hkc).sig.name := by
      rw [hrcn]; simp [hcs]
    have : rc' = rc := by
      apply row_eq_of_name_eq_nodup hnd hrc'P hrc
      rw [← hsig'.1, hrcn']
    subst this
    exact ⟨_, hcmem, hsig', rfl⟩
  simp only at hck
  subst hck
  rw [← hcsig.2.2] at hseed
  rw [hseed] at hseedI
  exact Option.some.inj hseedI

/-- The zero check's template run at an installed container is the installing step's run. -/
theorem installed_run (hprov : P.Provenance) {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) {sibs : List Name} (hsibs : sibs = i.b.types.map (·.sig.name))
    {tContainers : List (Name × ContainerAt SessionHead Name)}
    {tOutss : List (List (DExpr SessionHead))} {tReg : Registry} {nst : Nat}
    (hcat : ContainerCatalogueT P.rows sibs tContainers i.syn.seeds)
    (hnst : nst = i.syn.registry.length)
    (hrun : if nst = 0 then tReg = [] ∧ tOutss = i.syn.seeds
      else Leap.SessionTheory.ReplaceQueueAt
        (fun | .name n => (tContainers.find? (·.1 == n)).map Prod.snd | .priv _ => none)
        (sibs.map .name) SessionHead.priv Leap.SessionTheory.sessionLitSupport
        i.b.params (i.syn.universes.map Leap.EndStatement.RawUniv.param) List.nil i.syn.seeds tOutss tReg) :
    tOutss = i.syn.outss ∧ tReg = i.syn.registry := by
  have hlay := i.layout
  have hrq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcat₁ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : ∀ r ∈ i.P₀.rows, r ∈ P.rows := fun r hr => i.rows_sub r (List.mem_append_left _ hr)
  by_cases h0 : nst = 0
  · simp only [h0, ↓reduceIte] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hreg : i.syn.registry = [] := List.eq_nil_of_length_eq_zero (hnst ▸ h0)
    rw [hreg] at hrq
    exact ⟨(replaceQueueAt_noalloc hrq rfl rfl).symm, hreg.symm⟩
  · simp only [h0, ↓reduceIte] at hrun
    subst hsibs
    let Q : SessionHead → Prop := fun hd => match hd with
      | .name n => n ∈ catalogueQueried i.syn.containers i.syn.seeds ∧
          n ∈ catalogueQueried tContainers i.syn.seeds
      | .priv _ => True
    have hallnd := fun r hr np ni cs rec refl nst all res idx hk =>
      former_all_nodup (P := P) hprov (r := r) hr (np := np) (ni := ni) (cs := cs) (rec := rec)
        (refl := refl) (nst := nst) (all := all) (res := res) (idx := idx) hk
    have hA : ∀ hd, Q hd → i.syn.containerFn hd =
        (fun | .name n => (tContainers.find? (·.1 == n)).map Prod.snd | .priv _ => none) hd := by
      intro hd hq
      cases hd with
      | name n => exact catalogue_find_agree hsub P.denotes.nodup hallnd hcat₁ hcat hq.1 hq.2
      | priv _ => rfl
    have hmem₁ : ∀ hd ci, i.syn.containerFn hd = some ci → ∃ n, hd = .name n ∧ (n, ci) ∈ i.syn.containers := by
      intro hd ci h
      cases hd with
      | name n => exact ⟨n, rfl, find?_fst_mem h⟩
      | priv _ => cases h
    have hq_of : ∀ ct (n : Name), (∀ m ∈ DExpr.constNames ct, m ∈ catalogueQueried i.syn.containers i.syn.seeds ∧
        m ∈ catalogueQueried tContainers i.syn.seeds) → DExprHeadsIn Q ct := by
      intro ct _ h
      exact dexprHeadsIn_of_constNames ct h
    have hcl : ∀ hd ci, Q hd → i.syn.containerFn hd = some ci →
        ∀ cs ∈ ci.siblingCtors, ∀ ct ∈ cs, DExprHeadsIn Q ct := by
      intro hd ci hq hc cs hcs ct hct
      obtain ⟨n, rfl, hm₁⟩ := hmem₁ _ _ hc
      have hc₂ := (hA _ hq).symm.trans hc
      have hm₂ : (n, ci) ∈ tContainers := find?_fst_mem hc₂
      apply dexprHeadsIn_of_constNames ct
      intro m hm
      refine ⟨?_, ?_⟩ <;>
        simp only [catalogueQueried, List.mem_flatMap, List.mem_append, List.mem_flatten] <;>
        exact ⟨ct, Or.inr ⟨(n, ci), by assumption, cs, hcs, hct⟩, hm⟩
    have hself : ∀ hd ci, i.syn.containerFn hd = some ci → ci.siblingOccs[ci.sortIdx]? = some ci.occ := by
      intro hd ci hc
      obtain ⟨n, rfl, hm⟩ := hmem₁ _ _ hc
      have h := hcat₁.2.2.1 _ hm
      dsimp only at h
      rw [h.2.2.2.2.2.1, h.1]
    have huniq : ∀ hd₁ ci₁ hd₂ ci₂, i.syn.containerFn hd₁ = some ci₁ → i.syn.containerFn hd₂ = some ci₂ →
        ∀ (j : Nat), (∃ h2, ci₁.siblingOccs[j]? = some (ci₂.siblingOccs[j]'h2)) →
        ci₁.siblingOccs = ci₂.siblingOccs := by
      intro hd₁ ci₁ hd₂ ci₂ hc₁ hc₂ j hj
      obtain ⟨n₁, rfl, hm₁⟩ := hmem₁ _ _ hc₁
      obtain ⟨n₂, rfl, hm₂⟩ := hmem₁ _ _ hc₂
      have h₁ := hcat₁.2.2.1 _ hm₁
      have h₂ := hcat₁.2.2.1 _ hm₂
      dsimp only at h₁ h₂
      obtain ⟨r₁, hr₁, _, _, _, _, _, _, _, _, _, _, _, hk₁⟩ := h₁.2.2.2.2.2.2.1
      obtain ⟨r₂, hr₂, _, _, _, _, _, _, _, _, _, _, _, hk₂⟩ := h₂.2.2.2.2.2.2.1
      exact former_all_unique hprov (hsub _ hr₁) (hsub _ hr₂) hk₁ hk₂ j hj
    have hinv : RegAllocInv i.syn.containerFn ([] : Registry) := ⟨List.nodup_nil, fun _ h => by cases h⟩
    have hq : ∀ item ∈ i.syn.seeds, ∀ ct ∈ item, DExprHeadsIn Q ct := by
      intro item hitem ct hct
      apply dexprHeadsIn_of_constNames ct
      intro m hm
      refine ⟨?_, ?_⟩ <;>
        simp only [catalogueQueried, List.mem_flatMap, List.mem_append, List.mem_flatten] <;>
        exact ⟨ct, Or.inl ⟨item, hitem, hct⟩, hm⟩
    obtain ⟨h1, h2⟩ := replaceQueueAt_agree hA hcl hself huniq hrq hinv hq hrun
    exact ⟨h1.symm, h2.symm⟩

end InstalledTemplate

/-! ### 5. The family map of a nested group -/

section FamilyMapSec

open Leap.SessionTheory (univCopy)

variable {P}

theorem installed_dims {ι : IndSig} {η : Head P.ζ (.inductive ι)} (i : InstalledBlock P η) :
    ι.nsorts = i.b.types.length ∧ ι.nnested = i.syn.registry.length := by
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  exact ⟨rfl, rfl⟩

variable (P)

/-- The sibling list of an entry's group carries the sort coordinates of the entry's container. -/
theorem group_sib_coords (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) :
    ∃ hlen : (gp.groupSibs (gp.groupOf a)).length = (bev.entry a).J.nsorts,
      ∀ j : Fin (bev.entry a).J.nsorts,
        P.ρ.coord ((gp.groupSibs (gp.groupOf a))[j.val]'(by rw [hlen]; exact j.isLt)) =
          some (.ind (bev.entry a).η j) := by
  obtain ⟨row, hrow, hnm, _, _, np, ni, cs, rec, refl, res, idx, hk, _, _⟩ := gp.entriesOK a
  have hcoord : P.ρ.coord row.name = some (.ind (bev.entry a).η (bev.entry a).sort) := by
    rw [hnm]; exact (bev.reads.2.2.2.2.2.1 a).1
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads row hrow
  obtain ⟨ι', η', s', dec, hrcEq, hdec, _⟩ := hform _ _ _ _ _ _ _ _ _ hk
  rw [hcoord, hrcEq] at hrc
  cases hrc
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  exact i.sibling_coords hrow hk hcoord

/-- What the zero check gives for the group of entry `a`, over the installing step `i` of its
container. -/
structure FamilyMap (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (a : Fin syn.registry.length) (i : InstalledBlock P (bev.entry a).η) where
  famAux : Fin i.syn.registry.length → Fin syn.registry.length
  key : ∀ τ : Fin i.syn.registry.length,
    let tk := (i.syn.registry[τ]).key
    let ek := (syn.registry[famAux τ]).key
    let ka := (syn.registry[a]).key
    ek.containerOcc = tk.containerOcc ∧ ek.containerSort = tk.containerSort ∧
    (∃ ls', tk.rawLevels.mapM (fun u => (univCopy i.syn.universes ka.rawLevels u).map (·.1)) = some ls' ∧
      ek.rawLevels = ls') ∧
    (∃ ps', tk.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels i.syn.universes ka.rawLevels q).map (DExpr.instTerms ka.abstractedParams 0)) =
          some ps' ∧
      ek.abstractedParams = ps')
  ordered : ∀ (mem : Fin (gp.groupSibs (gp.groupOf a)).length ⊕ Fin i.syn.registry.length)
    (e : Fin syn.registry.length),
    (match mem with
     | .inl s => gp.groupOf e = gp.groupOf a ∧ (syn.registry[e]).key.containerSort = s.val
     | .inr τ => e = famAux τ) →
    let tIdx := match mem with
      | .inl s => s.val | .inr τ => (gp.groupSibs (gp.groupOf a)).length + τ.val
    ∀ (c : Nat) (tCt bCt : DExpr SessionHead),
      (i.syn.outss[tIdx]?.bind (·[c]?)) = some tCt →
      (syn.outss[b.types.length + e.val]?.bind (·[c]?)) = some bCt →
      ∀ (k : Nat) (tDom bDom : DExpr SessionHead),
        DExpr.piDomainAt tCt k = some tDom → DExpr.piDomainAt bCt k = some bDom →
        ∀ a' : Fin syn.registry.length,
          DExpr.MentionsOutsidePeeledHead (matchedHead P b syn gp (gp.groupOf a) famAux tDom bDom)
            (.priv a'.val) bDom →
          pos (gp.groupOf a') < pos (gp.groupOf a)

/-- When the block's level can vanish and some container is nested, the zero check gives one
partition, ranks, and a family map for every entry over the installing step of its container. -/
theorem familyMap_of_layout (hprov : P.Provenance) {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs)
    (hzero : ∃ φ, syn.resultLevel.eval φ = 0)
    (hnest : ∃ a : Fin syn.registry.length, 0 < (bev.entry a).J.nnested) :
    ∃ (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat),
      ∀ (a : Fin syn.registry.length) (i : InstalledBlock P (bev.entry a).η),
        Nonempty (FamilyMap P b syn bev gp pos a i) := by
  obtain ⟨gp, pos, hz⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a₀, ha₀⟩ := hnest
  have htrig : syn.registry ≠ [] ∧ (∃ φ, syn.resultLevel.eval φ = 0) ∧ ∃ g, gp.groupNested g > 0 := by
    refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt), hzero,
      gp.groupOf a₀, ?_⟩
    rw [(group_of_entry P b syn bev hprov gp a₀).2.1]; exact ha₀
  refine ⟨gp, pos, fun a i => ?_⟩
  obtain ⟨tC, tS, tO, tR, tP, tL, hlen, hpin, hcat, hrun, famAux, hkey, hord⟩ := hz htrig (gp.groupOf a)
  obtain ⟨hslen, hsco⟩ := group_sib_coords P b syn bev hprov gp a
  have hsibs := installed_sibs i hslen hsco
  obtain ⟨rfl, rfl, rfl⟩ := installed_template i hsibs hlen hpin
  have hnst : gp.groupNested (gp.groupOf a) = i.syn.registry.length := by
    rw [(group_of_entry P b syn bev hprov gp a).2.1, (installed_dims i).2]
  obtain ⟨rfl, rfl⟩ := installed_run hprov i hsibs hcat hnst hrun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlv, hpr⟩ := gp.entriesOK a
  refine ⟨⟨famAux, fun τ => ?_, fun mem => ?_⟩⟩
  · have hk := hkey τ
    simp only at hk ⊢
    rw [hlv, hpr]
    exact hk
  · rcases mem with s | τ
    · intro e hm _ c tCt bCt h1 h2 k tDom bDom h3 h4 a' hment
      exact hord (.inl s) e hm c tCt bCt h1 h2 k tDom bDom h3 h4 a'
        (by unfold matchedHead at hment; exact hment)
    · intro e hm _ c tCt bCt h1 h2 k tDom bDom h3 h4 a' hment
      exact hord (.inr τ) e hm c tCt bCt h1 h2 k tDom bDom h3 h4 a'
        (by unfold matchedHead at hment; exact hment)

end FamilyMapSec

/-! ### The states of two entries of one group -/

section EntryStates

open Leap.SessionTheory (famAxSigs famAxPrefix axEnvPrefix axEnvAux_get_base axEnvPrefix_sigs)

theorem pubEnv_paramsUp_ok :
    bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok := by
  have hPwf0 : P.E[bev.fe.params] ⊢ ok := by
    have h := bev.fe.params_wf.appendCtxWF (Γ := .nil) .nil
    simpa using h
  have h1 := hPwf0.map (axEnvPrefix P.E
    (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length
    (Nat.le_refl _))
  simpa only [axEnvPrefix_sigs] using h1

/-- A conversion from an entry's parameter reading in the public environment, moved into the
block's environment. -/
theorem entry_defeq_lift (a : Fin syn.registry.length) (q : Fin (bev.entry a).J.nparams)
    {X : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np}
    (h : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ (bev.entry a).d q ≡ X :
      (bev.fe.pubEnv.get ((bev.entry a).η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.paramType
        (bev.entry a).us (bev.entry a).d q) :
    let I := blockOf P b syn bev
    DefeqNoRec P.E I (I.params.map (.step .refl)) (auxParams P b syn bev a q) (primMap P b syn bev X)
      (((P.E.snoc (.inductive I)).get (.there (bev.entry a).η)).block.paramType
        (bev.entry a).us (auxParams P b syn bev a) q) := by
  intro I
  let e := bev.entry a
  let p := b.types.length
  let prePub := famAxPrefix P.ζ syn.universes.length p
  have h1 := primMap_defeq P b syn bev h
  have hΓ : primMapCtx P b syn bev (bev.fe.paramsUp p) = I.params.map (.step .refl) := by
    simpa [primMapCtx, Leap.SessionTheory.FormerEv.paramsUp, I, blockOf] using
      axMapCtx_of_prefix (.step (sig := .inductive (blockSig P b syn bev)) .refl)
        (primTerm P b syn bev) bev.fe.params
  have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub := by
    have hget := axEnvAux_get_base P.E
      (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s)) p (Nat.le_refl p) e.η
    exact congrArg Entry.block hget |>.trans (Entry.block_map _ _)
  have hblkSnoc : ((P.E.snoc (.inductive I)).get (.there e.η)).block =
      (P.E.get e.η).block.map (.step .refl) :=
    Entry.block_map (P.E.get e.η) (.step .refl)
  have hty : primMap P b syn bev ((bev.fe.pubEnv.get (e.η.map prePub)).block.paramType e.us e.d q) =
      ((P.E.snoc (.inductive I)).get (.there e.η)).block.paramType e.us (auxParams P b syn bev a) q := by
    rw [hblkPub, hblkSnoc]
    unfold Inductive.paramType
    dsimp only [Inductive.map, primMap]
    rw [← Ctx.entry_map, ← Expr.map_instL, ← axMap_subst, axMap_of_prefix, Expr.map_instL, Ctx.entry_map]
    rfl
  rw [hΓ, hty] at h1
  exact h1

/-- Two entries whose parameter trees agree at a position have convertible parameters there,
at the first entry's parameter type. -/
theorem entry_params_defeq (a a' : Fin syn.registry.length) (q : Fin (bev.entry a).J.nparams)
    (q' : Fin (bev.entry a').J.nparams)
    (htree : (syn.registry[a]).key.abstractedParams[q.val]? =
      (syn.registry[a']).key.abstractedParams[q'.val]?) :
    let I := blockOf P b syn bev
    DefeqNoRec P.E I (I.params.map (.step .refl))
      (auxParams P b syn bev a' q') (auxParams P b syn bev a q)
      (((P.E.snoc (.inductive I)).get (.there (bev.entry a).η)).block.paramType
        (bev.entry a).us (auxParams P b syn bev a) q) := by
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hPwfPub := pubEnv_paramsUp_ok P b syn bev
  obtain ⟨_, _, hargs, hrd⟩ := bev.reads.2.2.2.2.2.1 a
  obtain ⟨_, _, hargs', hrd'⟩ := bev.reads.2.2.2.2.2.1 a'
  have hq₁ : q.val < (syn.registry[a]).key.abstractedParams.length := by
    have := hargs; simp only [List.length_map] at this; omega
  have hq₂ : q'.val < (syn.registry[a']).key.abstractedParams.length := by
    have := hargs'; simp only [List.length_map] at this; omega
  have htreeEq : (syn.registry[a]).key.abstractedParams[q.val]'hq₁ =
      (syn.registry[a']).key.abstractedParams[q'.val]'hq₂ := by
    rw [List.getElem?_eq_getElem hq₁, List.getElem?_eq_getElem hq₂] at htree
    exact Option.some.inj htree
  have hr := (hrd q).1
  have hr' := (hrd' q').1
  simp only [List.getElem_map] at hr hr'
  rw [htreeEq] at hr
  have hdef := reads_unique_defeq_ctx hEnvPub hPwfPub (ctxEquiv_refl hPwfPub) hr hr'
    (entryEv_d_typed P b syn bev a q)
  exact .symm (entry_defeq_lift P b syn bev a q hdef)

/-- A `StateEqNoRec` from equal signatures, heads, sorts and levels and convertible parameters. -/
theorem stateEqNoRec_of_fields {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {J₁ J₂ : IndSig} (hJ : J₁ = J₂) (η₁ : Head ζ₀ (.inductive J₁)) (η₂ : Head ζ₀ (.inductive J₂))
    (hη : HEq η₁ η₂) (s₁ : Fin J₁.nsorts) (s₂ : Fin J₂.nsorts) (hs : HEq s₁ s₂)
    (ls₁ : Fin J₁.nlevels → Level ι.nlevels) (ls₂ : Fin J₂.nlevels → Level ι.nlevels)
    (hls : ∀ (i : Nat) (h₁ : i < J₁.nlevels) (h₂ : i < J₂.nlevels), ls₁ ⟨i, h₁⟩ = ls₂ ⟨i, h₂⟩)
    (ps₁ : Fin J₁.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams)
    (ps₂ : Fin J₂.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams)
    (hps : ∀ (q : Fin J₂.nparams) (h₁ : q.val < J₁.nparams),
      DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps₁ ⟨q.val, h₁⟩) (ps₂ q)
        (((E₀.snoc (.inductive I)).get (.there η₂)).block.paramType ls₂ ps₂ q)) :
    StateEqNoRec E₀ I ⟨J₁, η₁, s₁, ls₁, ps₁⟩ ⟨J₂, η₂, s₂, ls₂, ps₂⟩ := by
  subst hJ
  cases hη; cases hs
  have hlsEq : ls₁ = ls₂ := funext fun i => hls i.val i.isLt i.isLt
  subst hlsEq
  exact ⟨ps₁, rfl, fun q => hps q q.isLt⟩

/-- The entry of `a`'s group at sibling sort `s₁` has the state of `a`'s family at that sort. -/
theorem sibEntry_state (hprov : P.Provenance)
    (gp : GroupPartition P.rows syn.registry) (a : Fin syn.registry.length)
    (s₁ : Fin (bev.entry a).J.nsorts) :
    StateEqNoRec P.E (blockOf P b syn bev)
      (nestedStates P b syn bev (sibEntry P b syn bev hprov gp a s₁))
      ((nestedStates P b syn bev a).fam (.inl s₁)) := by
  let e := sibEntry P b syn bev hprov gp a s₁
  obtain ⟨hg, hs⟩ := sibEntry_spec P b syn bev hprov gp a s₁
  obtain ⟨hslen, hsco⟩ := group_sib_coords P b syn bev hprov gp a
  obtain ⟨hce, hlvE, _, _⟩ := bev.reads.2.2.2.2.2.1 e
  obtain ⟨_, hlvA, _, _⟩ := bev.reads.2.2.2.2.2.1 a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlE, hpE⟩ := gp.entriesOK e
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlA, hpA⟩ := gp.entriesOK a
  have hocc := gp.occ e
  rw [hg, hs] at hocc
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hocc
  have hca := hsco s₁
  simp only [hget] at hca
  rw [hce] at hca
  simp only [Option.some.injEq] at hca
  obtain ⟨hJ, hη, hsort⟩ := RoleCoord.ind.inj hca
  have hlev : (syn.registry[e]).key.rawLevels = (syn.registry[a]).key.rawLevels := by
    rw [hlE, hlA, hg]
  have hpar : (syn.registry[e]).key.abstractedParams = (syn.registry[a]).key.abstractedParams := by
    rw [hpE, hpA, hg]
  apply stateEqNoRec_of_fields hJ _ _ hη _ _ hsort
  · intro i h₁ h₂
    obtain ⟨husE, hdE⟩ := hlvE
    obtain ⟨husA, hdA⟩ := hlvA
    have dE := hdE ⟨i, h₁⟩
    have dA := hdA ⟨i, h₂⟩
    simp only [List.getElem_map] at dE dA
    simp only [hlev] at dE
    exact ULevel.Denotes.det bev.universes_nodup dE dA
  · intro q h₁
    exact entry_params_defeq P b syn bev a e q ⟨q.val, h₁⟩ (by rw [hpar])

end EntryStates

/-! ### The states of an auxiliary family member -/

section FamAuxState

open Leap.SessionTheory (famAxSigs famAxPrefix axEnvPrefix axEnvPrefix_sigs univCopy)

theorem mapM_some_getElem {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
      ∀ (k : Nat) (hk : k < l.length), ∃ hk' : k < l'.length, f l[k] = some l'[k]
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | x :: xs, l', h, k, hk => by
    rw [List.mapM_cons] at h
    cases hy : f x with
    | none => simp [hy] at h
    | some y =>
      cases hys : xs.mapM f with
      | none => simp [hy, hys] at h
      | some ys =>
        simp [hy, hys] at h
        subst h
        cases k with
        | zero => exact ⟨by simp, hy⟩
        | succ k =>
          obtain ⟨hk', h'⟩ := mapM_some_getElem hys k (by simp at hk; omega)
          exact ⟨by simp; omega, h'⟩

theorem dexprToTerm_priv_congr {p p' : Nat → Name} :
    ∀ d : DExpr SessionHead, (dexprToTerm p d).toOpen.AvoidsPriv p → dexprToTerm p d = dexprToTerm p' d
  | .bound _, _ => rfl
  | .sort _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl
  | .const (.name _) _, _ => rfl
  | .const (.priv a) _, h => absurd rfl (h a)
  | .app f x, h => by
    have h' : (dexprToTerm p f).toOpen.AvoidsPriv p ∧ (dexprToTerm p x).toOpen.AvoidsPriv p := h
    change Term.app (dexprToTerm p f) (dexprToTerm p x) = Term.app (dexprToTerm p' f) (dexprToTerm p' x)
    rw [dexprToTerm_priv_congr f h'.1, dexprToTerm_priv_congr x h'.2]
  | .lam t u, h => by
    have h' : (dexprToTerm p t).toOpen.AvoidsPriv p ∧ (dexprToTerm p u).toOpen.AvoidsPriv p := h
    change Term.lam (dexprToTerm p t) (dexprToTerm p u) = Term.lam (dexprToTerm p' t) (dexprToTerm p' u)
    rw [dexprToTerm_priv_congr t h'.1, dexprToTerm_priv_congr u h'.2]
  | .pi t u, h => by
    have h' : (dexprToTerm p t).toOpen.AvoidsPriv p ∧ (dexprToTerm p u).toOpen.AvoidsPriv p := h
    change Term.pi (dexprToTerm p t) (dexprToTerm p u) = Term.pi (dexprToTerm p' t) (dexprToTerm p' u)
    rw [dexprToTerm_priv_congr t h'.1, dexprToTerm_priv_congr u h'.2]
  | .letE t v u, h => by
    have h' : (dexprToTerm p t).toOpen.AvoidsPriv p ∧ (dexprToTerm p v).toOpen.AvoidsPriv p ∧
        (dexprToTerm p u).toOpen.AvoidsPriv p := h
    change Term.letE (dexprToTerm p t) (dexprToTerm p v) (dexprToTerm p u) =
      Term.letE (dexprToTerm p' t) (dexprToTerm p' v) (dexprToTerm p' u)
    rw [dexprToTerm_priv_congr t h'.1, dexprToTerm_priv_congr v h'.2.1, dexprToTerm_priv_congr u h'.2.2]
  | .proj (.name o) i s, h => by
    have h' : (dexprToTerm p s).toOpen.AvoidsPriv p := h.2
    change Term.proj o i (dexprToTerm p s) = Term.proj o i (dexprToTerm p' s)
    rw [dexprToTerm_priv_congr s h']
  | .proj (.priv a) _ _, h => absurd rfl (h.1 a)

theorem pubAxRoles_coord_priv_none_nat (n : Nat) :
    (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv n) = none := by
  apply axRoles_coord_none
  · exact coord_none_of_not_mem_rows P (bev.priv_fresh n).1
  · intro s _ heq
    exact (bev.priv_fresh n).2 (heq ▸ primNamesFn_mem_blockRowNames b syn s)

theorem heq_head_map_prefix {ζ₁ ζ₂ : Sigs} {σ σ' : Sig} (p q : Sigs.Prefix ζ₁ ζ₂) (η : Head ζ₁ σ)
    (η' : Head ζ₂ σ') (h : HEq η' (η.map p)) : HEq (η.map q) η' := by
  rw [Leap.SessionTheory.sigsPrefix_eq q p]; exact h.symm

private theorem famAux_state_core_param
    {P₀ : Pred} {b' : BlockDecl} {syn' : BlockSyn b'} {bev' : BlockEv P₀ b' syn'}
    (ext : (P₀.E.snoc (.inductive (blockOf P₀ b' syn' bev'))).as ⟶ P.E.as)
    {rs' : List Row} (lay' : BlockLayoutPos P₀.rows b' syn' rs')
    (roles' : Roles.Extends (blockRoles P₀ b' syn' bev') P.ρ ext)
    {us : Fin (blockSig P₀ b' syn' bev').nlevels → Level syn.universes.length}
    {d : Fin (blockSig P₀ b' syn' bev').nparams → Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length bev.fe.np}
    {rawA : List RawUniv} (hrawLen : rawA.length = (blockSig P₀ b' syn' bev').nlevels)
    (hus : ∀ k : Fin (blockSig P₀ b' syn' bev').nlevels,
      ULevel.Denotes syn.universes (ULevel.ofRaw (rawA[k.val]'(by omega))) (us k))
    {dsA : List (DExpr SessionHead)} (hdsLen : dsA.length = (blockSig P₀ b' syn' bev').nparams)
    (hdsRd : ∀ q : Fin (blockSig P₀ b' syn' bev').nparams,
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup (LocalTele.ofCtx (bev.fe.paramsUp b.types.length))
        (fun _ => none) (dexprToTerm bev.priv (dsA[q.val]'(by omega))) (d q))
    (hdTy : ∀ q : Fin (blockSig P₀ b' syn' bev').nparams,
      ∃ Tq, bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d q : Tq)
    (hdwf : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d ⊣
      ((bev.fe.pubEnv.get ((Head.here.map ext.sigs).map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params){us})
    (a₁ : Fin syn'.registry.length) (e : Fin syn.registry.length)
    (hpar : ∃ ps', (syn'.registry[a₁.val]).key.abstractedParams.mapM
        (fun q => (DExpr.copyLevels syn'.universes rawA q).map (DExpr.instTerms dsA 0)) = some ps' ∧
      (syn.registry[e]).key.abstractedParams = ps')
    (q : Fin (bev.entry e).J.nparams) (h₁ : q.val < (bev'.entry a₁).J.nparams) :
    DefeqNoRec P.E (blockOf P b syn bev) ((blockOf P b syn bev).params.map (.step .refl))
      (((((auxParams P₀ b' syn' bev' a₁ ⟨q.val, h₁⟩).mapHead
        (((Sigs.Prefix.step .refl).trans ext.sigs).toHeadRen.liftSelf
          (.inductive (blockSig P₀ b' syn' bev')))).instSelf (Head.here.map ext.sigs)).map
        (.step .refl)){us}.subst (fun q => primMap P b syn bev (d q)))
      (primMap P b syn bev ((bev.entry e).d q))
      ((((P.E.snoc (.inductive (blockOf P b syn bev))).get (.there (bev.entry e).η)).block.paramType
        (bev.entry e).us (fun q => primMap P b syn bev ((bev.entry e).d q)) q)) := by
  let I' := blockOf P₀ b' syn' bev'
  let p := b.types.length
  let prePub := famAxPrefix P.ζ syn.universes.length p
  let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s)) p
    (Nat.le_refl _)
  have hprePubSigs : prePubEnv.sigs = prePub :=
    axEnvPrefix_sigs P.E (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s)) p (Nat.le_refl _)
  have hpubExt : Roles.Extends P.ρ (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh) prePubEnv :=
    axRoles_extends P.ρ (fun s : Fin p => bev.fe.A (Fin.castAdd syn.registry.length s))
      (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
      (fun s => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s)))
      p (Nat.le_refl _)
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hPwfPub := pubEnv_paramsUp_ok P b syn bev
  have hblk : (P.E.get (Head.here.map ext.sigs)).block = (I'.map (.step .refl)).map ext.sigs := by
    rw [Leap.SessionTheory.block_map ext Head.here]; rfl
  obtain ⟨_, _, hargs', hrd'⟩ := bev'.reads.2.2.2.2.2.1 a₁
  obtain ⟨_, _, _, hrdE⟩ := bev.reads.2.2.2.2.2.1 e
  let q' : Fin (bev'.entry a₁).J.nparams := ⟨q.val, h₁⟩
  obtain ⟨ps', hmapP, hps'⟩ := hpar
  have hqT : q.val < (syn'.registry[a₁.val]).key.abstractedParams.length := by
    have := hargs'; simp only [List.length_map] at this; exact this ▸ h₁
  obtain ⟨hqP, hcpP⟩ := mapM_some_getElem hmapP q.val hqT
  obtain ⟨copied, hcopy, hinst⟩ := Option.map_eq_some_iff.mp hcpP
  have r0 : Reads bev'.fe.pubEnv .all (pubAxRoles P₀ bev'.fe bev'.primNames_nodup bev'.names_fresh)
      syn'.universes bev'.universes_nodup (LocalTele.ofCtx (bev'.fe.paramsUp b'.types.length))
      (fun _ => none) (dexprToTerm bev'.priv ((syn'.registry[a₁.val]).key.abstractedParams[q.val]'hqT))
      ((bev'.entry a₁).d q') := by
    simpa [dexprToTerm, List.getElem_map] using (hrd' q').1
  have hav := avoidsPriv_of_reads (pubAxRoles_coord_priv_none_nat P₀ b' syn' bev') r0
  rw [dexprToTerm_priv_congr (p' := bev.priv) _ hav] at r0
  have r1 := reads_primMap P₀ b' syn' bev' lay' r0
  have hΓ' : axMapCtx (.step .refl) (primTerm P₀ b' syn' bev') (bev'.fe.paramsUp b'.types.length) =
      I'.params.map (.step .refl) := by
    simpa [Leap.SessionTheory.FormerEv.paramsUp, I', blockOf] using
      axMapCtx_of_prefix (.step (sig := .inductive (blockSig P₀ b' syn' bev')) .refl)
        (primTerm P₀ b' syn' bev') bev'.fe.params
  rw [localTeleAxMap_ofCtx, hΓ'] at r1
  have r2 := Reads.map roles' r1
  rw [localTeleMap_ofCtx] at r2
  have r3 := reads_copyLevels bev'.universes_nodup bev.universes_nodup bev.priv hrawLen hus hcopy r2
  rw [localTeleInstL_ofCtx] at r3
  have r4 := Reads.map hpubExt r3
  rw [localTeleMap_ofCtx, hprePubSigs] at r4
  have hty2 := (((auxSort_params_typed P₀ b' syn' bev' a₁ q').toDefeq.map ext).instLevel us).map prePubEnv
  rw [hprePubSigs] at hty2
  have hblkPub : (bev.fe.pubEnv.get ((Head.here.map ext.sigs).map prePub)).block =
      ((I'.map (.step .refl)).map ext.sigs).map prePub := by
    rw [← hprePubSigs, Leap.SessionTheory.block_map prePubEnv, hblk]
  have hdwf' : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ d ⊣
      ((((I'.params.map (.step .refl)).map ext.sigs){us}).map prePub) := by
    rw [Ctx.map_instL]
    rw [hblkPub] at hdwf
    exact hdwf
  have hΓ₁ : bev.fe.pubEnv[(((I'.params.map (.step .refl)).map ext.sigs){us}).map prePub] ⊢ ok := by
    have hparWF : P.E[(P.E.get (Head.here.map ext.sigs)).block.params] ⊢ ok := by
      simpa using (P.wf.inductiveWF (Head.here.map ext.sigs)).params.appendCtxWF .nil
    rw [hblk] at hparWF
    have h1 := (hparWF.instLevel us).map prePubEnv
    rw [hprePubSigs] at h1
    exact h1
  have hsub : LocalTeleSubst bev.fe.pubEnv
      (LocalTele.ofCtx ((((I'.params.map (.step .refl)).map ext.sigs){us}).map prePub))
      (LocalTele.ofCtx (bev.fe.paramsUp p)) (Subst.liftN d 0) d := by
    refine ⟨?_, ?_⟩
    · rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hdwf'
    · intro v; rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst, Expr.subst_id]; rfl
  have hbase : LocalTeleSubst bev.fe.pubEnv (LocalTele.ofCtx (bev.fe.paramsUp p))
      (LocalTele.ofCtx (bev.fe.paramsUp p)) (fun v => .var (Fin.castAdd 0 v)) Subst.id := by
    refine ⟨?_, ?_⟩
    · rw [localTele_ofCtx_toCtx]; exact SubstWF.id hPwfPub
    · intro v; rw [localTele_ofCtx_letSubst, Expr.subst_id]; rfl
  have r5 := reads_instTerms hEnvPub bev.priv hPwfPub hdsLen hdsRd hdTy (depth := 0)
    (by rw [localTele_ofCtx_toCtx]; exact hΓ₁) hsub hbase r4
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty2)
  have rE := (hrdE q).1
  simp only [List.getElem_map] at rE
  simp only [hps'] at rE
  rw [← hinst] at rE
  have hdef := reads_unique_defeq_ctx hEnvPub hPwfPub (ctxEquiv_refl hPwfPub) rE r5
    (entryEv_d_typed P b syn bev e q)
  have hlift := entry_defeq_lift P b syn bev e q hdef
  have hX : primMap P b syn bev
      ((((((primMap P₀ b' syn' bev' ((bev'.entry a₁).d q')).map ext.sigs){us}).map prePub).subst
        (Subst.liftN d 0))) =
      ((((auxParams P₀ b' syn' bev' a₁ q').mapHead
        (((Sigs.Prefix.step .refl).trans ext.sigs).toHeadRen.liftSelf
          (.inductive (blockSig P₀ b' syn' bev')))).instSelf (Head.here.map ext.sigs)).map
        (.step .refl)){us}.subst (fun q => primMap P b syn bev (d q)) := by
    rw [Expr.instSelf_prefix_liftSelf]
    unfold primMap
    rw [← axMap_subst, axMap_of_prefix, Expr.map_instL]
    rfl
  rw [hX] at hlift
  exact .symm hlift

/-- The state of an entry whose key is the installing step's auxiliary key, with levels copied and
parameters instantiated, is the container family's state at that auxiliary sort. -/
theorem famAux_state_core {J : IndSig} {η : Head P.ζ (.inductive J)} (i : InstalledBlock P η)
    (s : Fin J.nsorts) (us : Fin J.nlevels → Level syn.universes.length)
    (d : Fin J.nparams → Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length bev.fe.np)
    (rawA : List RawUniv) (hrawLen : rawA.length = J.nlevels)
    (hus : ∀ k : Fin J.nlevels,
      ULevel.Denotes syn.universes (ULevel.ofRaw (rawA[k.val]'(by omega))) (us k))
    (dsA : List (DExpr SessionHead)) (hdsLen : dsA.length = J.nparams)
    (hdsRd : ∀ q : Fin J.nparams,
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup (LocalTele.ofCtx (bev.fe.paramsUp b.types.length))
        (fun _ => none) (dexprToTerm bev.priv (dsA[q.val]'(by omega))) (d q))
    (hdTy : ∀ q : Fin J.nparams, ∃ Tq, bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d q : Tq)
    (hdwf : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d ⊣
      ((bev.fe.pubEnv.get (η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params){us})
    (a₁ : Fin J.nnested) (e : Fin syn.registry.length)
    (hocc : (syn.registry[e]).key.containerOcc =
      (i.syn.registry[a₁.val]'(by rw [← (installed_dims i).2]; exact a₁.isLt)).key.containerOcc)
    (hlev : ∃ ls', (i.syn.registry[a₁.val]'(by rw [← (installed_dims i).2]; exact a₁.isLt)).key.rawLevels.mapM
        (fun u => (univCopy i.syn.universes rawA u).map (·.1)) = some ls' ∧
      (syn.registry[e]).key.rawLevels = ls')
    (hpar : ∃ ps', (i.syn.registry[a₁.val]'(by rw [← (installed_dims i).2]; exact a₁.isLt)).key.abstractedParams.mapM
        (fun q => (DExpr.copyLevels i.syn.universes rawA q).map (DExpr.instTerms dsA 0)) = some ps' ∧
      (syn.registry[e]).key.abstractedParams = ps') :
    StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev e)
      ((⟨J, η, s, us, fun q => primMap P b syn bev (d q)⟩ : NestedState P.E (blockOf P b syn bev)).fam
        (.inr a₁)) := by
  rcases i with ⟨P₀, b', syn', rs', bev', ext, rfl, lay', rows_sub', rfl, roles'⟩
  dsimp only at hocc hlev hpar
  let I' := blockOf P₀ b' syn' bev'
  have hblk : (P.E.get (Head.here.map ext.sigs)).block = (I'.map (.step .refl)).map ext.sigs := by
    rw [Leap.SessionTheory.block_map ext Head.here]; rfl
  simp only [NestedState.fam]
  rw [hblk, Inductive.map_comp]
  apply StateEqNoRec.symm P.wf
  obtain ⟨hco', hlv', _, _⟩ := bev'.reads.2.2.2.2.2.1 a₁
  obtain ⟨hcoE, hlvE, _, _⟩ := bev.reads.2.2.2.2.2.1 e
  have hc1 := ((blockRoles_extends P₀ b' syn' bev').trans roles').coord_mono _ _ hco'
  rw [hocc] at hcoE
  have hc2 := Option.some.inj (hcoE.symm.trans hc1)
  obtain ⟨hJ, hη, hsort⟩ := RoleCoord.ind.inj hc2
  refine stateEqNoRec_of_fields hJ.symm _ _
    (heq_head_map_prefix _ _ _ _ hη) _ _ hsort.symm _ _ ?_ _ _ ?_
  · intro k h₁ h₂
    obtain ⟨hus', hd'⟩ := hlv'
    obtain ⟨husE, hdE⟩ := hlvE
    obtain ⟨ls', hmap, hls'⟩ := hlev
    have dT := hd' ⟨k, h₁⟩
    simp only [List.getElem_map] at dT
    have hkT : k < (syn'.registry[a₁.val]).key.rawLevels.length := by
      have := hus'; simp only [List.length_map] at this; exact this ▸ h₁
    obtain ⟨hk', hcp⟩ := mapM_some_getElem hmap k hkT
    obtain ⟨⟨u', r⟩, hcu, hu'⟩ := Option.map_eq_some_iff.mp hcp
    have dC := univCopy_denotes bev'.universes_nodup bev.universes_nodup hrawLen hus dT hcu
    have dE := hdE ⟨k, h₂⟩
    simp only [List.getElem_map] at dE
    simp only [hls'] at dE
    simp only at hu'
    rw [← hu'] at dE
    exact ULevel.Denotes.det bev.universes_nodup dC dE
  · intro q h₁
    exact famAux_state_core_param P b syn bev ext lay' roles' hrawLen hus hdsLen hdsRd hdTy hdwf
      a₁ e hpar q h₁

/-- The state of an auxiliary sort of `a`'s container is that of its family image. -/
theorem famAux_state (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (a : Fin syn.registry.length) (i : InstalledBlock P (bev.entry a).η)
    (F : FamilyMap P b syn bev gp pos a i) (a₁ : Fin (bev.entry a).J.nnested) :
    StateEqNoRec P.E (blockOf P b syn bev)
      (nestedStates P b syn bev (F.famAux (a₁.cast (installed_dims i).2)))
      ((nestedStates P b syn bev a).fam (.inr a₁)) := by
  obtain ⟨_, ⟨hus, hdus⟩, hargs, hrd⟩ := bev.reads.2.2.2.2.2.1 a
  obtain ⟨hocc, -, hlev, hpar⟩ := F.key (a₁.cast (installed_dims i).2)
  exact famAux_state_core P b syn bev i (bev.entry a).sort (bev.entry a).us (bev.entry a).d
    (syn.registry[a]).key.rawLevels (by simpa using hus)
    (fun k => by simpa [List.getElem_map] using hdus k)
    (syn.registry[a]).key.abstractedParams (by simpa using hargs)
    (fun q => by simpa [dexprToTerm, List.getElem_map] using (hrd q).1)
    (fun q => ⟨_, entryEv_d_typed P b syn bev a q⟩) (entryEv_d_substWF P b syn bev a)
    a₁ _ hocc hlev hpar

end FamAuxState

/-! ### 6. Index typing of ordinary children -/

section IdxTyping

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

theorem pi_body_isTypeR {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} (Δ : Ctx ζ ℓ n m) {e : Expr ζ ℓ m} {l : Level ℓ},
      E[Γ] ⊢[K] Δ.pi e : .sort l → E[Γ ++ Δ] ⊢[K] e typ
  | _, .nil, _, l, h => ⟨l, h⟩
  | _, .snoc Δ _, _, _, h => by
    obtain ⟨_, hforall⟩ := pi_body_isTypeR Δ h
    exact hforall.forallE_inv.2

/-- The indices of a positive child field are typed at the target state's index telescope: the
field's conversion types the `Π` telescope ending in the target's sort, whose inversion types each
index. -/
theorem posField_idxTyping (hE₀ : EnvWF E₀) {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {st : NestedState E₀ I} {c : Fin (st.sig.nctors st.sort)}
    {isChild : Fin (st.sig.ctors st.sort c).nfields → Bool} {f : Fin (st.sig.ctors st.sort c).nfields}
    (pf : NestedPosField S st c isChild f) (k' : Fin nStates) (htgt : pf.target = .inr k') :
    NestedTarget.IdxEqNoRec S (by omega)
      (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
      (.inr k')
      (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
      (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl)) := by
  obtain ⟨arity, tele, _, target, indices, conv, _⟩ := pf
  dsimp only at htgt ⊢
  subst htgt
  obtain ⟨_, hpi⟩ := conv.right
  obtain ⟨_, hind⟩ := pi_body_isTypeR _ hpi
  obtain ⟨ps₁, is₁, hps, his, _⟩ := DefeqR.ind_inv hind
  have hB : InductiveWF (E₀.snoc (.inductive I)) (.there (S k').head) .noRec :=
    (hE₀.inductiveWF (S k').head).map (.step (sig := .inductive ι) .refl) (fun _ _ _ => trivial)
      HeadRuleSet.noRec_quotRegular
  intro i
  have h := hB.indexType_conv i hps his
  have hblk : ((E₀.snoc (.inductive I)).get (.there (S k').head)).block =
      (E₀.get (S k').head).block.map (.step .refl) :=
    Entry.block_map (E₀.get (S k').head) (.step .refl)
  have hwk : ∀ q, ((((S k').params q).wkN f.val).wkN arity) =
      ((S k').params q).rename (Fin.castLE (by omega)) := by
    intro q
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename]
    congr 1
  unfold Inductive.indexType at h
  rw [hblk] at h
  simp only [hwk] at h
  exact h

/-- The `idxTyping` field of `NestedZeroGraph`, for any certificate. -/
theorem zero_idxTyping (hE₀ : EnvWF E₀) {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k)) :
    ∀ (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
      (fd : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (his : ((hvalid k).ctors c).isChild fd = true)
      (k' : Fin nStates)
      (htgt : (((hvalid k).ctors c).ordChild fd his).target = .inr k'),
      let pf := ((hvalid k).ctors c).ordChild fd his
      NestedTarget.IdxEqNoRec S (by omega)
        ((S k).ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt) ++
          pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
        (.inr k')
        (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
        (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl)) :=
  fun _ _ _ _ k' htgt => posField_idxTyping hE₀ _ k' htgt

end IdxTyping

end Model

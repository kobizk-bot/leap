import JS.Types.Metatheory.Transitivity
import JS.Types.Metatheory.Substitution

/-!
# Subtyping under substitution

Substituting types for type variables preserves subtyping, so a subtyping fact about the types
of generic code holds for each instantiation.
-/

namespace JS.Types

theorem List.attach_map_eq {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

@[simp] theorem Ty.subst_union (σ : List (String × Ty)) (ms : List Ty) :
    (Ty.union ms).subst σ = .union (ms.map (·.subst σ)) := by
  rw [Ty.subst]; exact congrArg _ (List.attach_map_eq ms (·.subst σ))

@[simp] theorem Ty.subst_tuple (σ : List (String × Ty)) (ts : List Ty) (ro : Bool) :
    (Ty.tuple ts ro).subst σ = .tuple (ts.map (·.subst σ)) ro := by
  rw [Ty.subst]; exact congrArg (Ty.tuple · ro) (List.attach_map_eq ts (·.subst σ))

@[simp] theorem Ty.subst_array (σ : List (String × Ty)) (t : Ty) (ro : Bool) :
    (Ty.array t ro).subst σ = .array (t.subst σ) ro := by
  rw [Ty.subst]

@[simp] theorem Ty.subst_object (σ : List (String × Ty)) (fs : List Field) :
    (Ty.object fs).subst σ = .object (fs.map fun f => (f.1, f.2.1, f.2.2.subst σ)) := by
  rw [Ty.subst]
  exact congrArg _ (List.attach_map_eq fs (fun f => (f.1, f.2.1, f.2.2.subst σ)))

/-- The substitution under the binders of a function type. -/
def Ty.under (σ : List (String × Ty)) (tps : List String) : List (String × Ty) :=
  σ.filter fun (a, _) => !tps.contains a

@[simp] theorem Ty.subst_fn (σ : List (String × Ty)) (tps : List String) (r : Ty) (ps : List Ty)
    (rest : Option Ty) (res : Ty) :
    (Ty.fn tps r ps rest res).subst σ =
      .fn tps (r.subst (Ty.under σ tps)) (ps.map (·.subst (Ty.under σ tps)))
        (rest.map (·.subst (Ty.under σ tps))) (res.subst (Ty.under σ tps)) := by
  rw [Ty.subst]
  simp only [Ty.under]
  congr 1
  · exact List.attach_map_eq ps _
  · cases rest <;> rfl

@[simp] theorem Ty.subst_intrinsic (σ : List (String × Ty)) (n : String) (c : Option Ty) :
    (Ty.intrinsic n c).subst σ = .intrinsic n (c.map (·.subst σ)) := by
  rw [Ty.subst]; cases c <;> rfl

@[simp] theorem Ty.subst_var (σ : List (String × Ty)) (a : String) :
    (Ty.var a).subst σ = (σ.lookup a).getD (.var a) := by rw [Ty.subst]

@[simp] theorem Ty.subst_lit (σ : List (String × Ty)) (l : Lit) : (Ty.lit l).subst σ = .lit l := by
  simp [Ty.subst]

theorem litBelow_union_iff {l : Lit} {ts : List Ty} :
    litBelow l (.union ts) = true ↔ ∃ t ∈ ts, litBelow l t = true := by
  rw [litBelow.eq_def]
  simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists, exists_prop]

theorem litBelow_subst (σ : List (String × Ty)) (l : Lit) (t : Ty) (h : litBelow l t = true) :
    litBelow l (t.subst σ) = true := by
  cases t with
  | union ts =>
    obtain ⟨m, hm, hh⟩ := litBelow_union_iff.mp h
    rw [Ty.subst_union]
    exact litBelow_union_iff.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, litBelow_subst σ l m hh⟩
  | var a => simp [litBelow] at h
  | array | tuple | object | fn | intrinsic => simp [litBelow] at h
  | lit => simpa using h
  | _ => simpa [Ty.subst] using h
termination_by sizeOf t
decreasing_by simp_wf; have := List.sizeOf_lt_of_mem hm; simp_all; omega

theorem sub_lit_iff (l : Lit) (t : Ty) : sub (.lit l) t = true ↔ litBelow l t = true := by
  rw [sub_lit]

@[simp] theorem Ty.subst_never (σ : List (String × Ty)) : Ty.never.subst σ = .never := by simp [Ty.subst]
@[simp] theorem Ty.subst_unknown (σ : List (String × Ty)) : Ty.unknown.subst σ = .unknown := by simp [Ty.subst]
@[simp] theorem Ty.subst_undefined (σ : List (String × Ty)) : Ty.undefined.subst σ = .undefined := by
  simp [Ty.subst]
@[simp] theorem Ty.subst_null (σ : List (String × Ty)) : Ty.null.subst σ = .null := by simp [Ty.subst]
@[simp] theorem Ty.subst_boolean (σ : List (String × Ty)) : Ty.boolean.subst σ = .boolean := by simp [Ty.subst]
@[simp] theorem Ty.subst_number (σ : List (String × Ty)) : Ty.number.subst σ = .number := by simp [Ty.subst]
@[simp] theorem Ty.subst_string (σ : List (String × Ty)) : Ty.string.subst σ = .string := by simp [Ty.subst]
@[simp] theorem Ty.subst_nat (σ : List (String × Ty)) : Ty.nat.subst σ = .nat := by simp [Ty.subst]

theorem sub_union_right_eq (s : Ty) (ts : List Ty) (h1 : s ≠ .never) (h2 : ∀ ss, s ≠ .union ss)
    (h3 : s ≠ .boolean) : sub s (.union ts) = subAny s ts := by
  cases s <;> simp_all [sub]

private theorem union_right {σ : List (String × Ty)} {s : Ty} {ts : List Ty}
    (hs : sub s (.union ts) = subAny s ts) (h : sub s (.union ts) = true)
    (ih : ∀ t ∈ ts, sub s t = true → sub (s.subst σ) (t.subst σ) = true) :
    sub (s.subst σ) ((Ty.union ts).subst σ) = true := by
  rw [hs] at h
  obtain ⟨t, ht, hh⟩ := subAny_iff.mp h
  rw [Ty.subst_union]
  exact sub_union_intro _ (List.mem_map.mpr ⟨t, ht, rfl⟩) (ih t ht hh)

private theorem tupleSub_subst (σ : List (String × Ty)) (ro : Bool) :
    ∀ (ss ts : List Ty), (∀ a ∈ ss, ∀ b ∈ ts, (sub a b = true → sub (a.subst σ) (b.subst σ) = true) ∧
      (sub b a = true → sub (b.subst σ) (a.subst σ) = true)) →
    tupleSub ss ts ro = true → tupleSub (ss.map (·.subst σ)) (ts.map (·.subst σ)) ro = true
  | [], [], _, _ => by simp [tupleSub]
  | [], _ :: _, _, h => by simp [tupleSub] at h
  | _ :: _, [], _, h => by simp [tupleSub] at h
  | a :: ss, b :: ts, ih, h => by
    simp only [tupleSub, Bool.and_eq_true, Bool.or_eq_true, List.map_cons] at h ⊢
    obtain ⟨⟨hab, hba⟩, hrest⟩ := h
    refine ⟨⟨(ih a (by simp) b (by simp)).1 hab, hba.imp id (ih a (by simp) b (by simp)).2⟩, ?_⟩
    exact tupleSub_subst σ ro ss ts (fun a' ha b' hb => ih a' (by simp [ha]) b' (by simp [hb])) hrest

theorem lookup_map_field (σ : List (String × Ty)) (fs : List Field) (n : String) :
    (fs.map fun f => (f.1, f.2.1, f.2.2.subst σ)).lookup n =
      (fs.lookup n).map fun ku => (ku.1, ku.2.subst σ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨m, k, u⟩
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

private theorem fieldsSub_subst (σ : List (String × Ty)) (fs gs : List Field)
    (ih : ∀ a ∈ fs.map (·.2.2), ∀ b ∈ gs.map (·.2.2),
      (sub a b = true → sub (a.subst σ) (b.subst σ) = true) ∧
      (sub b a = true → sub (b.subst σ) (a.subst σ) = true))
    (h : fieldsSub fs gs = true) :
    fieldsSub (fs.map fun f => (f.1, f.2.1, f.2.2.subst σ)) (gs.map fun f => (f.1, f.2.1, f.2.2.subst σ)) = true := by
  apply (fieldsSub_iff _ _).mpr
  intro n m t hm
  obtain ⟨⟨n', m', t'⟩, hm', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨k, u, hu, hopt, hsub⟩ := (fieldSub_iff fs n' m' t').mp ((fieldsSub_iff fs gs).mp h n' m' t' hm')
  apply (fieldSub_iff _ n' m' _).mpr
  refine ⟨k, u.subst σ, by rw [lookup_map_field, hu]; rfl, hopt, ?_⟩
  have hi := ih u (List.mem_map.mpr ⟨(n', k, u), lookup_mem hu, rfl⟩) t'
    (List.mem_map.mpr ⟨(n', m', t'), hm', rfl⟩)
  cases hr : m'.readonly <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.not_eq_true'] at hsub ⊢
  · exact ⟨⟨hsub.1.1, hi.1 hsub.1.2⟩, hi.2 hsub.2⟩
  · exact hi.1 hsub

private def LeftTypes (ps' : List Ty) (rest' : Option Ty) : List Ty :=
  ps' ++ rest'.toList ++ [.unknown, .undefined]

private theorem LeftTypes.cons {a p : Ty} {ps : List Ty} {r : Option Ty}
    (h : a ∈ LeftTypes ps r) : a ∈ LeftTypes (p :: ps) r := by
  simp only [LeftTypes, List.mem_append, List.mem_cons] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

private theorem paramsSub_subst (σ : List (String × Ty)) :
    ∀ (n : Nat) (ps : List Ty) (rest : Option Ty) (ps' : List Ty) (rest' : Option Ty),
    ps.length + ps'.length ≤ n →
    (∀ a ∈ LeftTypes ps' rest', ∀ b ∈ ps ++ rest.toList,
      sub a b = true → sub (a.subst σ) (b.subst σ) = true) →
    paramsSub ps rest ps' rest' = true →
    paramsSub (ps.map (·.subst σ)) (rest.map (·.subst σ)) (ps'.map (·.subst σ))
      (rest'.map (·.subst σ)) = true := by
  intro n
  induction n with
  | zero =>
    intro ps rest ps' rest' hn ih h
    have hps : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hps' : ps' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hps hps'
    cases rest <;> cases rest' <;> simp only [paramsSub, List.map_nil, Option.map_none,
      Option.map_some] at h ⊢
    · rename_i r
      have := ih .unknown (by simp [LeftTypes]) r (by simp) h
      simpa using this
    · rename_i r u
      exact ih u (by simp [LeftTypes]) r (by simp) h
  | succ n ihn =>
    intro ps rest ps' rest' hn ih h
    cases ps with
    | nil =>
      cases ps' with
      | nil => exact ihn [] rest [] rest' (by simp) ih h
      | cons p' ps' =>
        have hrec := ihn [] rest ps' rest' (by simp at hn ⊢; omega)
          (fun a ha b hb => ih a (LeftTypes.cons ha) b hb)
        cases rest <;> cases rest' <;> simp only [paramsSub, Bool.and_eq_true, List.map_nil,
          List.map_cons, Option.map_some, Option.map_none, Bool.true_and] at h ⊢
        · exact hrec h
        · exact hrec h
        · exact ⟨ih p' (by simp [LeftTypes]) _ (by simp) h.1, hrec h.2⟩
        · exact ⟨ih p' (by simp [LeftTypes]) _ (by simp) h.1, hrec h.2⟩
    | cons p ps =>
      have mem {b : Ty} (hb : b ∈ ps ++ rest.toList) : b ∈ (p :: ps) ++ rest.toList :=
        List.mem_append.mpr ((List.mem_append.mp hb).imp (List.mem_cons_of_mem _) id)
      cases ps' with
      | nil =>
        have hrec := ihn ps rest [] rest' (by simp at hn ⊢; omega) (fun a ha b hb => ih a ha b (mem hb))
        have hun := ih .undefined (by simp [LeftTypes]) p (by simp)
        have hkn := ih .unknown (by simp [LeftTypes]) p (by simp)
        simp only [Ty.subst_undefined, Ty.subst_unknown] at hun hkn
        cases rest' <;> simp only [paramsSub, Bool.and_eq_true, List.map_nil, List.map_cons,
          Option.map_some, Option.map_none] at h ⊢
        · exact ⟨⟨hkn h.1.1, hun h.1.2⟩, hrec h.2⟩
        · exact ⟨⟨ih _ (by simp [LeftTypes]) p (by simp) h.1.1, hun h.1.2⟩, hrec h.2⟩
      | cons p' ps' =>
        have hrec := ihn ps rest ps' rest' (by simp at hn ⊢; omega)
          (fun a ha b hb => ih a (LeftTypes.cons ha) b (mem hb))
        cases rest <;> cases rest' <;> simp only [paramsSub, Bool.and_eq_true, List.map_cons,
          Option.map_some, Option.map_none] at h ⊢ <;>
          exact ⟨ih p' (by simp [LeftTypes]) p (by simp) h.1, hrec h.2⟩

private theorem size_field {a : Ty} {fs : List Field} (h : a ∈ fs.map (·.2.2)) :
    sizeOf a < sizeOf fs := by
  obtain ⟨⟨n, m, t⟩, hf, rfl⟩ := List.mem_map.mp h
  exact sizeOf_lt_of_mem_triple hf

private theorem LeftTypes.size {a : Ty} {ps : List Ty} {r : Option Ty} (h : a ∈ LeftTypes ps r) :
    sizeOf a ≤ sizeOf ps + sizeOf r := by
  simp only [LeftTypes, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with (h | h) | rfl | rfl
  · have := List.sizeOf_lt_of_mem h; omega
  · cases r with
    | none => simp at h
    | some u => simp only [Option.toList_some, List.mem_singleton] at h; subst a; simp; omega
  · cases ps <;> cases r <;> simp <;> omega
  · cases ps <;> cases r <;> simp <;> omega

private theorem size_params {b : Ty} {ps : List Ty} {r : Option Ty} (h : b ∈ ps ++ r.toList) :
    sizeOf b < sizeOf ps + sizeOf r := by
  rcases List.mem_append.mp h with h | h
  · have := List.sizeOf_lt_of_mem h; omega
  · cases r with
    | none => simp at h
    | some u => simp only [Option.toList_some, List.mem_singleton] at h; subst b; simp; omega

set_option maxHeartbeats 4000000 in
theorem sub_subst (σ : List (String × Ty)) (s t : Ty) (h : sub s t = true) :
    sub (s.subst σ) (t.subst σ) = true := by
  by_cases hu : t = .unknown
  · subst hu; rw [Ty.subst_unknown]; exact sub_unknown _
  cases s with
  | never => rw [Ty.subst_never]; exact never_sub _
  | union ss =>
    rw [Ty.subst_union]
    apply sub_union_left.mpr
    intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact sub_subst σ m' t (sub_union_left.mp h m' hm')
  | boolean =>
    obtain ⟨h1, h2⟩ := sub_boolean.mp h
    rw [Ty.subst_boolean]
    exact sub_boolean.mpr ⟨litBelow_subst σ _ t h1, litBelow_subst σ _ t h2⟩
  | lit l =>
    rw [Ty.subst_lit]
    exact (sub_lit_iff l _).mpr (litBelow_subst σ l t ((sub_lit_iff l t).mp h))
  | var a =>
    cases t with
    | union ts => exact union_right (by simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | var b =>
      simp only [sub, beq_iff_eq] at h
      subst h
      exact sub_refl _
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (simp [sub] at h)
  | array e ro =>
    cases t with
    | union ts => exact union_right (by simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | array e' ro' =>
      rw [Ty.subst_array, Ty.subst_array]
      simp only [sub] at h ⊢
      cases ro'
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        exact ⟨⟨h.1.1, sub_subst σ e e' h.1.2⟩, sub_subst σ e' e h.2⟩
      · simp only [↓reduceIte] at h ⊢
        exact sub_subst σ e e' h
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (simp [sub] at h)
  | tuple ss ro =>
    cases t with
    | union ts => exact union_right (by simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | tuple ts ro' =>
      rw [Ty.subst_tuple, Ty.subst_tuple]
      simp only [sub, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, tupleSub_subst σ ro' ss ts (fun a ha b hb =>
        ⟨sub_subst σ a b, sub_subst σ b a⟩) h.2⟩
    | array e ro' =>
      cases ro'
      · simp [sub] at h
      · rw [Ty.subst_tuple, Ty.subst_array]
        simp only [sub] at h ⊢
        apply allSub_iff.mpr
        intro m hm
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
        exact sub_subst σ m' e (allSub_iff.mp h m' hm')
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (simp [sub] at h)
  | object fs =>
    cases t with
    | union ts => exact union_right (by simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | object gs =>
      rw [Ty.subst_object, Ty.subst_object]
      simp only [sub, Bool.or_eq_true, beq_iff_eq] at h ⊢
      rcases h with h | h
      · subst h; exact .inl rfl
      · refine .inr (fieldsSub_subst σ fs gs (fun a ha b hb => ⟨sub_subst σ a b, sub_subst σ b a⟩) h)
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (simp [sub] at h)
  | fn tps r ps rest res =>
    cases t with
    | union ts => exact union_right (by simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | fn tps' r' ps' rest' res' =>
      simp only [sub, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, hr⟩, hres⟩, hps⟩ := h
      rw [Ty.subst_fn, Ty.subst_fn]
      simp only [sub, Bool.and_eq_true, beq_iff_eq, true_and]
      refine ⟨⟨sub_subst _ r' r hr, sub_subst _ res res' hres⟩, ?_⟩
      exact paramsSub_subst _ (ps.length + ps'.length) ps rest ps' rest' (Nat.le_refl _)
        (fun a ha b hb hab => sub_subst _ a b hab) hps
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (simp [sub] at h)
  | intrinsic n c =>
    cases t with
    | union ts => exact union_right (by cases c <;> simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | intrinsic n' c' =>
      simp only [sub, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sub_refl _
    | fn tps' r' ps' rest' res' =>
      cases c with
      | none => simp [sub] at h
      | some g =>
        have hg : sub g (.fn tps' r' ps' rest' res') = true := by simpa only [sub] using h
        have := sub_subst σ g _ hg
        rw [Ty.subst_intrinsic, Option.map_some]
        simp only [Ty.subst_fn, sub] at this ⊢
        exact this
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (cases c <;> simp [sub] at h)
  | _ =>
    cases t with
    | union ts => exact union_right (by simp [sub]) h (fun t' ht' hh => sub_subst σ _ t' hh)
    | _ => first | (rw [Ty.subst_unknown]; exact sub_unknown _) | (simp [sub] at h; done) | (simpa using h)
termination_by sizeOf s + sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals (try subst_vars)
  all_goals first
    | omega
    | (simp; omega)
    | (rename_i hmm; have := List.sizeOf_lt_of_mem hmm.1; simp; omega)
    | (have := List.sizeOf_lt_of_mem ht'; simp_all; omega)
    | (have := List.sizeOf_lt_of_mem ha; have := List.sizeOf_lt_of_mem hb; simp; omega)
    | (have := size_field ha; have := size_field hb; simp; omega)
    | (have := LeftTypes.size ha; have := size_params hb; simp; omega)

end JS.Types

namespace JS.Types

/-- Parameter subtyping under a substitution. -/
theorem paramsSub_subst_of (σ : List (String × Ty)) {ps : List Ty} {rest : Option Ty}
    {ps' : List Ty} {rest' : Option Ty} (h : paramsSub ps rest ps' rest' = true) :
    paramsSub (ps.map (·.subst σ)) (rest.map (·.subst σ)) (ps'.map (·.subst σ))
      (rest'.map (·.subst σ)) = true :=
  paramsSub_subst σ (ps.length + ps'.length) ps rest ps' rest' (Nat.le_refl _)
    (fun a _ b _ hab => sub_subst σ a b hab) h

end JS.Types

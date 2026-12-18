module

public import LeapRefinement.Host.BodyComposition
public import LeapRefinement.Host.Repeat
public import LeapRefinement.Models.Host

/-!
# Transfers: a body run under contract-obeying replies returns its source's value

`HasTransfer core source`: every returning run of `core` on a cursor whose replies obey their site contracts
(`CursorContractsOK`) returns the value `source` returns, without `Matches sourceCall`. The combinators build
transfers along a body's structure. `Arc::get_mut` is a sealed stand-in whose value is `arcGetMutModel`, and an
`.exclusive` reply obeys `ArcReplyOK`.
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated
  Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

/-- The value of the sealed stand-in `alloc.sync.Arc.get_mut`: always `some a`, with the `Option.getD` identity
write-back. No core or arm equation names the stand-in (the refusal gates), so every runtime `Arc::get_mut` is an
`.exclusive` site. -/
def arcGetMutModel {T : Type _} (_A : Type _) (a : alloc.sync.Arc T) :
    Result ((Option T) × (Option T → alloc.sync.Arc T)) :=
  ok (some a, fun o => o.getD a)

/-- Per-site reply contract for `.exclusive k`:
`o = some x → x = a ∧ ∀ y, back (some y) = y`, and `o = none → back none = a`. -/
def ArcReplyOK {T : Type _} (a : alloc.sync.Arc T)
    (reply : (Option T) × (Option T → alloc.sync.Arc T)) : Prop :=
  (∀ x, reply.1 = some x → x = a ∧ ∀ y, reply.2 (some y) = y) ∧
  (reply.1 = none → reply.2 none = a)

/-- `ArcReplyOK` is a theorem about the proof-device definition (not a field of
`ExtractionAndHostPremises`). -/
theorem arcGetMutModel_replyOK {T : Type _} (A : Type _) (a : alloc.sync.Arc T) :
    ∃ r, arcGetMutModel A a = ok r ∧ ArcReplyOK a r := by
  refine ⟨(some a, fun o => o.getD a), rfl, ?_, ?_⟩
  · intro x hx
    cases hx
    exact ⟨rfl, fun _ => rfl⟩
  · intro h
    cases h

/-- `Arc::get_mut` is `arcGetMutModel`. -/
def ArcGetMutIsModel : Prop :=
  ∀ {T : Type} (A : Type) (a : alloc.sync.Arc T),
    alloc.sync.Arc.get_mut A a = arcGetMutModel A a

/-- The sealed stand-in's value is the model. -/
theorem arcGetMutIsModel : ArcGetMutIsModel := fun A a => by
  rw [alloc.sync.Arc.get_mut.eq_source]; rfl

/-- Per-site reply contract for one cursor entry: `.exclusive` entries obey `ArcReplyOK`;
the other sites' replies are constrained by their cell rows (`ResourceReplay`). -/
def ReplyContractOK (r : ReplyAt signature) : Prop :=
  match r with
  | ⟨.exclusive _, arg, val, _⟩ => ArcReplyOK arg val
  | _ => True

/-- Every reply in cursor `q` obeys its site contract. -/
def CursorContractsOK (q : Cursor signature) : Prop :=
  ∀ r ∈ q, ReplyContractOK r

theorem CursorContractsOK.of_suffix {q₁ q₂ : Cursor signature}
    (h : CursorContractsOK (q₁ ++ q₂)) : CursorContractsOK q₂ := by
  intro r hr
  exact h r (List.mem_append_right q₁ hr)

/-- A generated body core transfers to its extracted `Kernel.Funs` source when every returning
execution under a contract-obeying cursor yields the exact `Kernel.Funs` return value (without
`Matches sourceCall` or `Factors.recover`). -/
def HasTransfer {α : Type} (core : Core signature α) (source : Result α) : Prop :=
  ∀ q out rest, core q = ok (out, rest) → CursorContractsOK q → source = ok out

/-- Pure lifts transfer immediately. -/
theorem hasTransfer_lift {α : Type} (source : Result α) :
    HasTransfer (BodyImplementation.lift (source := Generated.sourceCall) source).implementation.core source := by
  intro q out rest h _
  replace h := (Body.MatchesCore.lift source q out rest).1 h
  obtain ⟨v, hv, heq⟩ := bind_eq_ok h
  cases Result.ok_injective heq
  exact hv

/-- Sequential composition of transfers (backs the generator's bind induction). -/
theorem hasTransfer_bind {α β : Type} {first : Result α} {next : α → Result β}
    (f : BodyImplementation Generated.sourceCall first) (g : ∀ a, BodyImplementation Generated.sourceCall (next a))
    (hf : HasTransfer f.implementation.core first)
    (hg : ∀ a, HasTransfer (g a).implementation.core (next a)) :
    HasTransfer (f.bind g).implementation.core (first >>= next) := by
  intro q out rest h hq
  replace h := ((f.agrees.bind fun a => (g a).agrees) q out rest).1 h
  obtain ⟨⟨a, mid⟩, h1, h2⟩ := bind_eq_ok h
  obtain ⟨used, rfl, -⟩ := f.implementation.recovers _ a mid h1
  rw [hf _ a mid h1 hq, bind_tc_ok]
  exact hg a mid out rest h2 hq.of_suffix

/-- Loop induction for transfers (`BodyImplementation.iterate`). -/
theorem hasTransfer_iterate {S R : Type} {step : S → Result (Sum R S)}
    (round : ∀ s, BodyImplementation Generated.sourceCall (step s)) (start : S) {original : Result R}
    (returns : ∀ out, original = ok out ↔ repeatSource step start = ok out)
    (hround : ∀ s, HasTransfer (round s).implementation.core (step s)) :
    HasTransfer (BodyImplementation.iterate round start returns).implementation.core original := by
  have key : ∀ s q out rest,
      repeatCore (fun s => (round s).implementation.core) s q = ok (out, rest) →
      CursorContractsOK q → repeatSource step s = ok out := by
    partial_induct repeatCore
    intro loop ih s q out rest h hq
    obtain ⟨⟨action, mid⟩, taken, h⟩ := bind_eq_ok h
    obtain ⟨used, rfl, -⟩ := (round s).implementation.recovers _ action mid taken
    have hs := hround s _ action mid taken hq
    cases action with
    | inl v =>
      cases Result.ok_injective h
      rw [repeatSource, hs, bind_ok]
    | inr next =>
      rw [repeatSource, hs, bind_ok]
      exact ih next mid out rest h hq.of_suffix
  intro q out rest h hq
  replace h := (Body.MatchesCore.iterate (fun s => (round s).agrees) start q out rest).1 h
  exact (returns out).2 (key start q out rest h hq)

/-- Prefix-consuming contract recovery (`RecoversOn ReplyContractOK`) implies `HasTransfer`. -/
theorem hasTransfer_of_recoversOn {α : Type} {core : Core signature α} {source : Result α}
    (h : RecoversOn ReplyContractOK source core) : HasTransfer core source := by
  intro q out rest hrun hq
  obtain ⟨used, rfl, hrec⟩ := h q out rest hrun
  exact hrec (fun r hr => hq r (List.mem_append_left rest hr))

/-- Mutual/general recursion transfer: if every member's local `MBody` recovers `target i x`
under `ReplyContractOK`, then `BodyImplementation.mutual members i₀ x₀` transfers to `target i₀ x₀`. -/
theorem hasTransfer_mutual {I : Type} {In Out : I → Type}
    {target : ∀ i, In i → Result (Out i)}
    (members : ∀ i (x : In i), MBodyImpl Generated.sourceCall target (target i x))
    (hrec : ∀ i x, MBodyRecovers ReplyContractOK target (target i x) (members i x).body)
    (i₀ : I) (x₀ : In i₀) :
    HasTransfer (BodyImplementation.mutual members i₀ x₀).implementation.core (target i₀ x₀) :=
  hasTransfer_of_recoversOn (Body.mutual_recovers (fun i x => (members i x).body) hrec i₀ x₀)

/-- A body implementation transfers to the source it implements. -/
def Transfers {α : Type} {original : Result α} (b : BodyImplementation Generated.sourceCall original) : Prop :=
  HasTransfer b.implementation.core original

/-- The casts `derive_host_body` inserts at a split keep a transfer once the two sources agree. -/
theorem Transfers.mpr {α : Type} {o o' : Result α} (e : o = o')
    (H : BodyImplementation Generated.sourceCall o = BodyImplementation Generated.sourceCall o') {b : BodyImplementation Generated.sourceCall o'}
    (hb : Transfers b) : Transfers (H.mpr b) := by
  subst e
  exact hb

theorem Transfers.lift {α : Type} (source : Result α) :
    Transfers (BodyImplementation.lift source) :=
  hasTransfer_lift source

theorem Transfers.bind {α β : Type} {first : Result α} {next : α → Result β}
    {f : BodyImplementation Generated.sourceCall first} {g : ∀ a, BodyImplementation Generated.sourceCall (next a)}
    (hf : Transfers f) (hg : ∀ a, Transfers (g a)) : Transfers (f.bind g) :=
  hasTransfer_bind f g hf hg

/-- A `match` on a sum, as `derive_host_body` compiles it, transfers when each case does. -/
theorem Transfers.sum_cases {A B α : Type} {o : Result α} (x : A ⊕ B)
    (l : ∀ val, x = .inl val → BodyImplementation Generated.sourceCall o) (r : ∀ val, x = .inr val → BodyImplementation Generated.sourceCall o)
    (hl : ∀ val h, Transfers (l val h)) (hr : ∀ val h, Transfers (r val h)) :
    Transfers (Sum.casesOn (motive := fun t => x = t → BodyImplementation Generated.sourceCall o) x l r rfl) := by
  cases x with
  | inl val => exact hl val rfl
  | inr val => exact hr val rfl

/-- One step of a transfer proof over a derived body: a lift, a known callee
(`closing`), a bind, a split's cast (whose source equation `using` proves), a sum match, or a split. -/
syntax "transfer_step" (" using " tacticSeq)? (" closing " tacticSeq)? : tactic

macro_rules
  | `(tactic| transfer_step $[using $t]? $[closing $c]?) => do
    let mut alts : Array (Lean.TSyntax `tactic) := #[]
    alts := alts.push (← `(tactic| exact Transfers.lift _))
    if let some c := c then alts := alts.push (← `(tactic| ($c)))
    alts := alts.push (← `(tactic| refine Transfers.bind ?_ (fun _ => ?_)))
    if let some t := t then alts := alts.push (← `(tactic| refine Transfers.mpr (by $t) _ ?_))
    alts := alts.push (← `(tactic|
      (refine Transfers.sum_cases _ _ _ (fun _ h => ?_) (fun _ h => ?_) <;> subst h <;> dsimp only)))
    alts := alts.push (← `(tactic| split))
    `(tactic| first $[| $alts:tactic]*)

end Leap.Host.Transfer

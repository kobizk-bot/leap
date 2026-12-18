import Layered.Nbe.Physical.InitEngine
import Layered.Nbe.Physical.CoreSoundness

/-!
# Outer `nbe.rs` Entry Points Above `Proof.Core`

Specifications of the `nbe.rs` functions outside the `Proof.Core` fixed point that `check.rs`
and the worker store lifecycle call:
- `Derives.with_context`: a derivation does not depend on the frame's context number, so an
  independent judgment cached under one local table replays under the empty table.
- `store_clear_inv`, `store_release_values_inv`: `Store::clear` and `Store::release_values`
  re-establish `StoreInv` over the initial ghost, keeping `signatures`, `native` and
  `generation`.
- `check_value_sound`: a successful `Engine::check_value` yields a scoped
  `checkValue` derivation of the submitted value against the submitted type.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
  Leap.Refinement.Levels Leap.Refinement.Terms

namespace Layered.Nbe.Physical

/-! ### 1. Context Irrelevance of `Derives` -/

/-- `Derives` never reads `Δ.context`: every derivation transports to any context number. -/
theorem Derives.with_context {W : World} {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    ∀ c : Nat, Derives W { Δ with context := c } f := by
  induction h with
  | bound h1 h2 => intro c; exact .bound h1 h2
  | free h1 h2 h3 => intro c; exact .free h1 h2 h3
  | sort h1 h2 h3 => intro c; exact .sort h1 h2 h3
  | const h1 h2 h3 h4 => intro c; exact .const h1 h2 h3 h4
  | nat h1 => intro c; exact .nat h1
  | str h1 => intro c; exact .str h1
  | lam h1 h2 h3 => intro c; exact .lam h1 h2 h3
  | pi h1 h2 h3 => intro c; exact .pi h1 h2 h3
  | app h1 _ _ _ ih1 ih2 ih3 => intro c; exact .app h1 (ih1 c) (ih2 c) (ih3 c)
  | letE h1 _ _ ih1 ih2 => intro c; exact .letE h1 (ih1 c) (ih2 c)
  | proj h1 _ _ ih1 ih2 => intro c; exact .proj h1 (ih1 c) (ih2 c)
  | beta _ ih => intro c; exact .beta (ih c)
  | succLit h1 => intro c; exact .succLit h1
  | neutralApp h1 => intro c; exact .neutralApp h1
  | applySpineNil => intro c; exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => intro c; exact .applySpineCons (ih1 c) (ih2 c)
  | ctorProjNever h1 h2 h3 h4 h5 => intro c; exact .ctorProjNever h1 h2 h3 h4 h5
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 => intro c; exact .ctorProjChecked h1 h2 h3 h4 (ih1 c) (ih2 c)
  | neutralProj h1 => intro c; exact .neutralProj h1
  | strProj _ _ _ ih1 ih2 ih3 => intro c; exact .strProj (ih1 c) (ih2 c) (ih3 c)
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    intro c; exact .strNil h1 h2 h3 h4 h5 h6 h7 (ih1 c) (fun hc => ih2 hc c)
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .strCons (ih1 c) h2 h3 h4 h5 h6 h7 (ih2 c) (ih3 c) (ih4 c) (ih5 c) (fun hc => ih6 hc c)
  | strCtor h1 _ h3 h4 _ ih1 ih2 => intro c; exact .strCtor h1 (ih1 c) h3 h4 (ih2 c)
  | stringIO h1 h2 h3 => intro c; exact .stringIO h1 h2 h3
  | stringFullSchema h1 h2 h3 => intro c; exact .stringFullSchema h1 h2 h3
  | asNatLit _ ih => intro c; exact .asNatLit (ih c)
  | asNatZero _ h2 ih => intro c; exact .asNatZero (ih c) h2
  | asNatSucc _ h2 _ ih1 ih2 => intro c; exact .asNatSucc (ih1 c) h2 (ih2 c)
  | whnfRefl => intro c; exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => intro c; exact .whnfStep (ih1 c) (ih2 c)
  | stepLocal _ _ h3 ih1 ih2 => intro c; exact .stepLocal (ih1 c) (ih2 c) h3
  | stepProj _ _ _ ih1 ih2 ih3 => intro c; exact .stepProj (ih1 c) (ih2 c) (ih3 c)
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 => intro c; exact .stepNative h1 h2 h3 (ih1 c) (ih2 c) h6
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 => intro c; exact .stepDelta h1 h2 h3 h4 h5 (ih1 c) (ih2 c)
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .stepIota h1 h2 h3 h4 (ih1 c) (ih2 c) (ih3 c) (ih4 c) h9 h10 h11 h12 h13 (ih5 c) h15 (ih6 c) (ih7 c)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro c; exact .stepQuot h1 h2 h3 (ih1 c) (ih2 c) h6 (ih3 c) (ih4 c) h9
  | iotaPlain => intro c; exact .iotaPlain
  | iotaKLike _ ih => intro c; exact .iotaKLike (ih c)
  | etaSame => intro c; exact .etaSame
  | etaExpand h1 _ ih => intro c; exact .etaExpand h1 (ih c)
  | litSame => intro c; exact .litSame
  | litNat h1 => intro c; exact .litNat h1
  | litStr _ _ ih1 ih2 => intro c; exact .litStr (ih1 c) (ih2 c)
  | checkK => intro c; exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .checkPositive (ih1 c) (ih2 c) (ih3 c) h4 h5 h6 h7 (ih4 c) h9 (ih5 c)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .checkFamily (ih1 c) (ih2 c) (ih3 c) (ih4 c) (ih5 c)
  | quotPositive h1 h2 h3 _ ih => intro c; exact .quotPositive h1 h2 h3 (ih c)
  | quotFamily _ _ _ ih1 ih2 ih3 => intro c; exact .quotFamily (ih1 c) (ih2 c) (ih3 c)
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .kCtor (ih1 c) (ih2 c) h3 h4 h5 h6 h7 h8 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c)
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .structEta h1 h2 (ih1 c) (ih2 c) (ih3 c) h6 h7 h8 h9 h10 h11 h12 h13 (ih4 c) (ih5 c)
  | etaNotProp _ ih => intro c; exact .etaNotProp (ih c)
  | etaProofOnly _ _ ih1 ih2 => intro c; exact .etaProofOnly (ih1 c) (ih2 c)
  | etaFieldsDone => intro c; exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => intro c; exact .etaFieldsNext h1 (ih1 c) (ih2 c) (ih3 c)
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 => intro c; exact .proofOnly h1 h2 h3 h4 (ih1 c) (ih2 c) (ih3 c)
  | fieldsEnd _ h2 ih => intro c; exact .fieldsEnd (ih c) h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .fieldsStep (ih1 c) h2 (ih2 c) (ih3 c) h5 h6 (ih4 c) (ih5 c)
  | instManyNil => intro c; exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 => intro c; exact .instManyCons (ih1 c) h2 (ih2 c) (ih3 c)
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 => intro c; exact .majorPremise (ih1 c) (ih2 c) (ih3 c) h4 (ih4 c)
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => intro c; exact .sameFamily (ih1 c) (ih2 c) h3 (ih3 c)
  | convArgsNil => intro c; exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro c; exact .convArgsCons (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | convRefl => intro c; exact .convRefl
  | convCong _ ih => intro c; exact .convCong (ih c)
  | convStepL _ _ _ ih1 ih2 ih3 => intro c; exact .convStepL (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convStepR _ _ _ ih1 ih2 ih3 => intro c; exact .convStepR (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convWhnfL _ _ _ ih1 ih2 ih3 => intro c; exact .convWhnfL (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convWhnfR _ _ _ ih1 ih2 ih3 => intro c; exact .convWhnfR (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro c; exact .convLam (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) (ih7 c) (fun hd => ih8 hd c) (fun hd => ih9 hd c)
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .convLamNested (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) h11 h12 (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .bodiesTyped (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c)
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .convPi h1 h2 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h7 h8 h9 h10
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .convPiUnused h1 h2 h3 h4 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c)
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | convNeutral h1 _ ih => intro c; exact .convNeutral h1 (ih c)
  | convProj _ _ _ ih1 ih2 ih3 =>
    intro c; exact .convProj (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | convStrEq h1 h2 => intro c; exact .convStrEq h1 h2
  | convNatZero h1 h2 => intro c; exact .convNatZero h1 h2
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    intro c; exact .convNatPred h1 h2 (fun hd => ih1 hd c) (fun hd => ih2 hd c)
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .convProof h1 h2 (ih1 c) (ih2 c) (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c)
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro c; exact .convEta (ih1 c) (ih2 c) h3 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c)
      h8 h9 h10 h11 h12 (ih7 c) (ih8 c) (ih9 c) (ih10 c)
      (fun hd => ih11 hd c) (fun hd => ih12 hd c) (fun hd => ih13 hd c) (fun hd => ih14 hd c)
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro c; exact .convEtaR (ih1 c) (ih2 c) h3 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c)
      h8 h9 h10 h11 h12 (ih7 c) (ih8 c) (ih9 c) (ih10 c)
      (fun hd => ih11 hd c) (fun hd => ih12 hd c) (fun hd => ih13 hd c) (fun hd => ih14 hd c)
  | convNatL h1 _ ih => intro c; exact .convNatL h1 (ih c)
  | convNatR h1 _ ih => intro c; exact .convNatR h1 (ih c)
  | convStrL _ _ _ ih1 ih2 ih3 => intro c; exact .convStrL (ih1 c) (ih2 c) (ih3 c)
  | convStrR _ _ _ ih1 ih2 ih3 => intro c; exact .convStrR (ih1 c) (ih2 c) (ih3 c)
  | convStructEta _ ih => intro c; exact .convStructEta (ih c)
  | convStructEtaR _ ih => intro c; exact .convStructEtaR (ih c)
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .convUnit h1 h2 (ih1 c) (ih2 c) h5 h6 h7 h8 h9 h10 h11 (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .etaConv h1 h2 h3 h4 h5 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) (ih5 c)
  | etaConvFieldsNil => intro c; exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .etaConvFieldsCons (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c) (ih4 c)
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .etaConvPartial h1 h2 h3 h4 h5 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) (ih5 c)
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .etaConvUnderStep (ih1 c) h2 (ih2 c) h4 h5 h6 h7 h8 (ih3 c) (ih4 c) (ih5 c) (ih6 c)
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 => intro c; exact .etaConvUnderDone h1 h2 h3 h4 (ih1 c)
  | spinesNil => intro c; exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 => intro c; exact .spinesApp (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | spinesProof _ h2 _ ih1 ih2 => intro c; exact .spinesProof (ih1 c) h2 (ih2 c)
  | spinesAbsent _ h2 h3 ih => intro c; exact .spinesAbsent (ih c) h2 h3
  | sigArg h1 _ _ ih1 ih2 => intro c; exact .sigArg h1 (ih1 c) (ih2 c)
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 => intro c; exact .teleHere (ih1 c) h2 (ih2 c) (ih3 c) h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .teleNext h1 (ih1 c) h3 (ih2 c) h5 h6 (ih3 c) (ih4 c)
  | congRefl => intro c; exact .congRefl
  | congClosure h1 => intro c; exact .congClosure h1
  | congConv _ _ ih1 ih2 => intro c; exact .congConv (fun hd => ih1 hd c) (fun hd => ih2 hd c)
  | congOfBody _ ih => intro c; exact .congOfBody (ih c)
  | congNeutral h1 _ ih => intro c; exact .congNeutral h1 (ih c)
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .congPi (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | congArgsNil => intro c; exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => intro c; exact .congArgsCons (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | congBodyRefl => intro c; exact .congBodyRefl
  | congBodyClosure h1 => intro c; exact .congBodyClosure h1
  | congBodyNeutral h1 _ ih => intro c; exact .congBodyNeutral h1 (ih c)
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro c; exact .congBodyProj (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .congBodyLam (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | congBodyPi _ ih => intro c; exact .congBodyPi (ih c)
  | domLam _ ih => intro c; exact .domLam (ih c)
  | domPi _ ih => intro c; exact .domPi (ih c)
  | domLamType => intro c; exact .domLamType
  | constType h1 h2 h3 _ ih => intro c; exact .constType h1 h2 h3 (ih c)
  | headRigid => intro c; exact .headRigid
  | headLoc => intro c; exact .headLoc
  | headConst h1 h2 h3 _ ih => intro c; exact .headConst h1 h2 h3 (ih c)
  | headProj _ _ ih1 ih2 => intro c; exact .headProj (ih1 c) (ih2 c)
  | inferBound h1 h2 _ ih => intro c; exact .inferBound h1 h2 (ih c)
  | inferFree h1 h2 h3 => intro c; exact .inferFree h1 h2 h3
  | inferSort h1 h2 h3 => intro c; exact .inferSort h1 h2 h3
  | inferConst h1 h2 h3 h4 h5 _ ih => intro c; exact .inferConst h1 h2 h3 h4 h5 (ih c)
  | inferNat h1 h2 h3 => intro c; exact .inferNat h1 h2 h3
  | inferStr h1 _ ih => intro c; exact .inferStr h1 (ih c)
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 => intro c; exact .appIOUses h1 (ih1 c) (ih2 c) h4 (ih3 c) (ih4 c)
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 => intro c; exact .appIOAvoids h1 (ih1 c) (ih2 c) h4 h5 (ih3 c)
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .appFullUses h1 (ih1 c) (ih2 c) h4 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) (ih7 c) (ih8 c)
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .appFullAvoids h1 (ih1 c) (ih2 c) h4 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) h9 (ih7 c)
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .appFullLamClosed h1 h2 (ih1 c) (ih2 c) (ih3 c) h6 h7 (ih4 c) (ih5 c) (fun hd => ih6 hd c) (fun hd => ih7 hd c) h12
  | inferAgree h1 h2 _ ih => intro c; exact .inferAgree h1 h2 (ih c)
  | lamIO h1 _ h3 h4 ih => intro c; exact .lamIO h1 (ih c) h3 h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro c; exact .lamFull h1 (ih1 c) (ih2 c) (ih3 c) h5 h6 (ih4 c) h8 h9
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .inferPi h1 (ih1 c) (ih2 c) (ih3 c) h5 h6 (ih4 c) (ih5 c)
  | letIO h1 _ _ ih1 ih2 => intro c; exact .letIO h1 (ih1 c) (ih2 c)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .letFull h1 (ih1 c) (ih2 c) (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) (ih7 c) (ih8 c)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => intro c; exact .inferProj h1 (ih1 c) (ih2 c) (ih3 c)
  | ioOfFull _ ih => intro c; exact .ioOfFull (ih c)
  | vSortIO => intro c; exact .vSortIO
  | vSortFull h1 => intro c; exact .vSortFull h1
  | vNat h1 h2 => intro c; exact .vNat h1 h2
  | vStr _ ih => intro c; exact .vStr (ih c)
  | vLamIO _ ih => intro c; exact .vLamIO (ih c)
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 => intro c; exact .vLamFull (ih1 c) (ih2 c) (ih3 c) h4 h5 (ih4 c)
  | vPiIO h1 _ ih => intro c; exact .vPiIO h1 (ih c)
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 => intro c; exact .vPiFull (ih1 c) (ih2 c) (ih3 c) h4 h5 (ih4 c) (ih5 c)
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 => intro c; exact .vLamTypeFull (ih1 c) (ih2 c) h3 h4 (ih3 c) (ih4 c) (ih5 c)
  | vNeutral _ _ ih1 ih2 => intro c; exact .vNeutral (ih1 c) (ih2 c)
  | vtypeVariant h1 _ ih => intro c; exact .vtypeVariant h1 (ih c)
  | vtypeIOOfFull _ ih => intro c; exact .vtypeIOOfFull (ih c)
  | spineNil => intro c; exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 => intro c; exact .spineAppIO (ih1 c) h2 (ih2 c) (ih3 c)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .spineAppFull (ih1 c) h2 (ih2 c) (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c) (ih6 c) (ih7 c)
  | instPi _ ih => intro c; exact .instPi (ih c)
  | instLamType _ ih => intro c; exact .instLamType (ih c)
  | levelSort _ ih => intro c; exact .levelSort (ih c)
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .levelPi (ih1 c) h2 (ih2 c) (ih3 c) h5 h6 (ih4 c) (ih5 c)
  | levelNeutral _ _ _ ih1 ih2 ih3 => intro c; exact .levelNeutral (ih1 c) (ih2 c) (ih3 c)
  | propSort _ ih => intro c; exact .propSort (ih c)
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 => intro c; exact .propPi (ih1 c) h2 (ih2 c) h4 h5 (ih3 c) (ih4 c)
  | propYes _ _ _ h4 ih1 ih2 ih3 => intro c; exact .propYes (ih1 c) (ih2 c) (ih3 c) h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => intro c; exact .propNo (ih1 c) (ih2 c) (ih3 c) h4
  | propGuardSkip => intro c; exact .propGuardSkip
  | propGuardCheck _ ih => intro c; exact .propGuardCheck (ih c)
  | projPropIO => intro c; exact .projPropIO
  | projPropDeclared h1 => intro c; exact .projPropDeclared h1
  | projPropCheck h1 _ ih => intro c; exact .projPropCheck h1 (ih c)
  | projType _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .projType (ih1 c) h2 hs h3 h4 h5 (ih2 c) (ih3 c) (ih4 c) (ih5 c) (ih6 c) h11 (ih7 c) (ih8 c)
  | projFieldsDone => intro c; exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .projFieldsUses h1 (ih1 c) h3 (fun hp => ih2 hp c) (fun hp => ih3 hp c) (ih4 c) (ih5 c) (ih6 c)
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 => intro c; exact .projFieldsAvoids h1 (ih1 c) h3 h4 (ih2 c) (ih3 c)
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .checkValueBase (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c)
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 => intro c; exact .checkValueLamSame h1 h2 (ih1 c) h4 h5 (ih2 c)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .checkValueLamDiff h1 h2 h3 (ih1 c) (ih2 c) (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) h10 h11 (ih7 c)

/-- An independent judgment cached under a local table that is empty at some context replays
under the empty local table. -/
theorem Evidence.independent_reset {W : World} {T : LocalTable} {f : Form} {c0 : Nat}
    (hT : ∀ i, T c0 i = none) (h : Evidence W T .independent f) :
    Evidence W (fun _ _ => none) .independent f := by
  intro Δ hcur _
  have h0 := h { Δ with context := c0 } (fun i => (hcur i).trans (hT i).symm) trivial
  exact Derives.with_context h0 Δ.context

/-! ### 2. Store Lifecycle: `Store::clear` and `Store::release_values` -/

private theorem store_clear_levels {s s' : nbe.Store} (h : nbe.Store.clear s = ok s') :
    LevelArenaWF s'.u.levels := by
  unfold nbe.Store.clear at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  iterate 58 obtain ⟨_, _, h⟩ := bind_eq_ok h
  rcases s.last_scope with ⟨_, _, _, _⟩
  dsimp only at h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact universes_default_wf hu

/-- `PrunedCache::clear` leaves only default slots, which point at the root. -/
private theorem prunedCache_clear_root {pc pc' : nbe.PrunedCache} (h : nbe.PrunedCache.clear pc = ok pc') :
    ∀ sl ∈ pc'.slots.val, sl.pruned = nbe.ROOT ∧ sl.env = nbe.ROOT := by
  unfold nbe.PrunedCache.clear at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  split at h
  · rename_i hbt
    cases Result.ok_injective h
    subst hbt
    intro sl hsl
    have hnil : pc.slots.val = [] := by
      simp [alloc.vec.Vec.is_empty] at hb
      simpa using hb
    rw [hnil] at hsl; cases hsl
  · simp only [lift, bind_ok] at h
    obtain ⟨ps, hps, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hpsEq : ps = { env := 0#u32, pruned := 0#u32 } := by
      unfold nbe.PrunedSlot.Insts.CoreDefaultDefault.default nbe.EnvId.Insts.CoreDefaultDefault.default at hps
      simp only [bind_ok] at hps
      exact (Result.ok_injective hps).symm
    have hfill := core.slice.Slice.fill.spec nbe.PrunedSlot.Insts.CoreCloneClone pc.slots.slice ps
      (by simp [nbe.PrunedSlot.Insts.CoreCloneClone.clone])
    rw [hs1, WP.spec_ok] at hfill
    intro sl hsl
    have hsl' : sl ∈ s1.val := hsl
    rw [hfill.2] at hsl'
    have := List.eq_of_mem_replicate hsl'
    subst this
    rw [hpsEq]
    unfold nbe.ROOT
    exact ⟨rfl, rfl⟩

theorem store_clear_pruned {s s' : nbe.Store} (h : nbe.Store.clear s = ok s') :
    ∀ sl ∈ s'.pruned_cache.slots.val, sl.pruned = nbe.ROOT ∧ sl.env = nbe.ROOT := by
  unfold nbe.Store.clear at h
  iterate 9 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pc, hpc, h⟩ := bind_eq_ok h
  iterate 49 obtain ⟨_, _, h⟩ := bind_eq_ok h
  rcases s.last_scope with ⟨_, _, _, _⟩
  dsimp only at h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact prunedCache_clear_root hpc

private theorem signaturesOK_reset {W : World} {G : Ghost} {s : nbe.Store} {env : env.Environment}
    {s' : nbe.Store} (hinv : StoreInv W G s env) (hsig : s'.signatures = s.signatures) :
    SignaturesOK W Ghost.init ⟨s', env⟩ := by
  intro n sig hm
  change (n, sig) ∈ s'.signatures.contents.entries at hm
  rw [hsig] at hm
  obtain ⟨hp, ha⟩ := hinv.signatures n sig hm
  exact ⟨fun i hi hb => Evidence.independent_reset
    (fun j => hinv.localsContextBound (s.context.val + 1) j (Nat.lt_succ_self _)) (hp i hi hb), ha⟩

private theorem nativeOK_transfer {W : World} {G : Ghost} {s : nbe.Store} {env : env.Environment}
    {s' : nbe.Store} (hinv : StoreInv W G s env) (hnat : s'.native = s.native) :
    NativeOK W ⟨s', env⟩ := by
  intro n yes hm
  change (n, yes) ∈ s'.native.contents.entries at hm
  rw [hnat] at hm
  exact hinv.native n yes hm

/-- `Store::clear` re-establishes `StoreInv` over the initial ghost at context
`0`, keeping `signatures`, `native` and `generation`. -/
theorem store_clear_inv {W : World} {G : Ghost} {s s' : nbe.Store} {env : env.Environment}
    (hinv : StoreInv W G s env) (h : nbe.Store.clear s = ok s') :
    StoreInv W Ghost.init s' env ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨hpost, hsig, hnat, hgen⟩ := store_clear_spec hinv.clearable h
  exact ⟨storeInv_of_post_init hpost (store_clear_pruned h) (store_clear_levels h) (nativeOK_transfer hinv hnat)
    (signaturesOK_reset hinv hsig), hpost.empty.context, hsig, hnat, hgen⟩

/-- `Store::release_values` replaces the store by a default one carrying over
`signatures`, `native` and `generation`, and re-establishes `StoreInv` over the initial ghost. -/
theorem store_release_values_inv {W : World} {G : Ghost} {s s' : nbe.Store}
    {env : env.Environment}
    (hinv : StoreInv W G s env) (h : nbe.Store.release_values s = ok s') :
    StoreInv W Ghost.init s' env ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.release_values core.mem.take at h
  obtain ⟨⟨hm, _⟩, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  obtain ⟨⟨hm1, _⟩, hhm1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, hhm1⟩ := bind_eq_ok hhm1
  cases Result.ok_injective hhm1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hpost, _, _, _⟩ := store_default_spec hs1
  have hpost' :
      StorePostInit { s1 with
        native := s.native, signatures := s.signatures,
        generation := s.generation, verdict_known := s.verdict_known } := by
    cases hpost with
    | mk hcl hemp hvals hspines hsa henvs hfv hlists hnats hsubsts hlocals hlids =>
      exact ⟨by cases hcl; constructor <;> assumption,
        by cases hemp; constructor <;> assumption,
        hvals, hspines, hsa, henvs, hfv, hlists, hnats, hsubsts, hlocals, hlids⟩
  have hlv : LevelArenaWF s1.u.levels := store_default_levels hs1
  exact ⟨storeInv_of_post_init hpost' (fun sl hsl => store_default_pruned_root hs1 sl hsl) hlv (nativeOK_transfer hinv rfl)
    (signaturesOK_reset hinv rfl), hpost.empty.context, rfl, rfl, rfl⟩


/-! ### 3. Replaying Evidence in the Frames of a Checking Scope -/

/-- The frames of `Δ`'s local context and checking scope that are current under `T`. -/
def ScopeFrame (T : LocalTable) (Δ Δ' : Ctx) : Prop :=
  FrameCurrent Δ' T ∧ Δ'.context = Δ.context ∧ Δ'.params = Δ.params ∧ Δ'.scope = Δ.scope ∧
    Δ'.unsafe_ = Δ.unsafe_ ∧ Δ'.partial_ = Δ.partial_

theorem allows_of_context {o : LocalOrigin} {Δ Δ' : Ctx} (h : o.Allows Δ)
    (hc : Δ'.context = Δ.context) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c =>
    change Δ.context = c at h
    change Δ'.context = c
    rw [hc]; exact h

theorem ScopeFrame.shrink {T T' : LocalTable} {Δ Δ' : Ctx} (hg : LocalTable.Grows T T')
    (h : ScopeFrame T' Δ Δ') :
    ScopeFrame T Δ { Δ' with locals := T Δ'.context } ∧ LocalsExtends (T Δ'.context) Δ'.locals :=
  ⟨⟨fun _ => rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   fun i l hl => by rw [h.1 i]; exact hg Δ'.context i l hl⟩

theorem replay_mono {W : World} {T T' : LocalTable} {Δ : Ctx} {f : Form}
    (hg : LocalTable.Grows T T') (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' f) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' f := fun _ hf =>
  let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  (h _ hs).mono_locals he

theorem replay_conv_mono {W : World} {T T' : LocalTable} {Δ : Ctx} {a b : CVal}
    (hg : LocalTable.Grows T T')
    (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a)) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a) :=
  fun _ hf =>
    let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
    (h _ hs).imp (fun h1 => h1.mono_locals he) (fun h1 => h1.mono_locals he)

theorem Evidence.replay {W : World} {T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {f : Form}
    (h : Evidence W T o f) (ho : o.Allows Δ) :
    ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' f := fun Δ' hf =>
  h Δ' hf.1 (allows_of_context ho hf.2.1)

theorem ConversionEvidence.replay {W : World} {T : LocalTable} {o : LocalOrigin} {Δ : Ctx}
    {a b : CVal} (h : ConversionEvidence W T o a b) (ho : o.Allows Δ) :
    ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' (.conv a b) ∨ Derives W Δ' (.conv b a) :=
  fun Δ' hf => h Δ' hf.1 (allows_of_context ho hf.2.1)

theorem ScopedEvidence.replay {W : World} {G : Ghost} {o : LocalOrigin} {Δ : Ctx} {f : Form}
    (hsc : G.scopes Δ.scope = some ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩)
    (h : ScopedEvidence W G o Δ.scope f) (ho : o.Allows Δ) :
    ∀ Δ', ScopeFrame G.locals Δ Δ' → Derives W Δ' f := by
  obtain ⟨info, hinfo, hd⟩ := h
  have hEq : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ := Option.some.inj (hinfo.symm.trans hsc)
  subst hEq
  intro Δ' ⟨hcur, hc, hp, hs, hu, hpa⟩
  exact hd Δ' hcur hp hs hu hpa (allows_of_context ho hc)

/-- A judgment replaying in every frame of `Δ`'s scope is scoped evidence at `Δ`'s context. -/
theorem ScopedEvidence.of_replay {W : World} {G : Ghost} {Δ : Ctx} {f : Form}
    (hsc : G.scopes Δ.scope = some ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩)
    (h : ∀ Δ', ScopeFrame G.locals Δ Δ' → Derives W Δ' f) :
    ScopedEvidence W G (.dependent Δ.context) Δ.scope f :=
  ⟨_, hsc, fun Δ' hcur hp hs hu hpa hal => h Δ' ⟨hcur, hal, hp, hs, hu, hpa⟩⟩

theorem EnginePost.trans_withD {W : World} {G G1 G2 : Ghost} {Δ : Ctx}
    {en e1 e2 : nbe.Engine} {d1 : U32}
    (h1 : EnginePost W G Δ en e1 G1) (h2 : EnginePost W G1 Δ { e1 with d := d1 } e2 G2) :
    EnginePost W G Δ en { e2 with d := en.d } G2 :=
  { inv := Inv.withD h2.inv en.d
    ext := h1.ext.trans h2.ext
    ghost := h1.ghost.trans h2.ghost h1.ext
    sameEnv := h2.sameEnv.trans h1.sameEnv
    sameT := h2.sameT.trans h1.sameT
    samePacked := h2.samePacked.trans h1.samePacked
    sameExtra := h2.sameExtra.trans h1.sameExtra
    sameDeclMeta := h2.sameDeclMeta.trans h1.sameDeclMeta
    sameKnown := h2.sameKnown.trans h1.sameKnown
    sameLocalsVec := h2.sameLocalsVec.trans h1.sameLocalsVec
    sameContext := h2.sameContext.trans h1.sameContext
    sameGeneration := h2.sameGeneration.trans h1.sameGeneration
    sameParams := h2.sameParams.trans h1.sameParams
    sameScope := h2.sameScope.trans h1.sameScope
    sameUnsafe := h2.sameUnsafe.trans h1.sameUnsafe
    sameSynContext := h2.sameSynContext.trans h1.sameSynContext
    sameD := rfl
    sameNative := h2.sameNative.trans h1.sameNative
    sameVerdictKnown := h2.sameVerdictKnown.trans h1.sameVerdictKnown }

theorem EnginePost.withD_self {W : World} {G G1 : Ghost} {Δ : Ctx} {en e1 : nbe.Engine}
    (h1 : EnginePost W G Δ en e1 G1) : EnginePost W G Δ en { e1 with d := en.d } G1 := by
  have heq : { e1 with d := en.d } = e1 := by
    have hd := h1.sameD
    cases e1; simp_all
  rw [heq]; exact h1

/-! ### 4. `Engine::check_value` -/

private theorem vec_push_val' {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Deferred domain checks `(dv, denv, b)` of `check_value`: `dv` reads a value and `denv` an
environment, both below depth `d` and usable in `Δ`. -/
def PendingOK (G : Ghost) (Δ : Ctx) (R : Rd) (d : Nat) (l : List (nbe.V × nbe.EnvId × U32)) : Prop :=
  ∀ p ∈ l, ∃ dv σ, ReadsVal R p.1 dv ∧ EnvRep R p.2.1 σ ∧ dv.Below d ∧ σ.Below d ∧
    (G.handles.val p.1).Allows Δ ∧ (G.handles.env p.2.1).Allows Δ

/-- Every deferred domain check `(dv, denv, b)` succeeded: `b` evaluates in `denv` to a value
convertible with `dv`, in every frame of `Δ`'s scope current under `T`. -/
def PendingDone (W : World) (T : LocalTable) (Δ : Ctx) (R : Rd)
    (l : List (nbe.V × nbe.EnvId × U32)) : Prop :=
  ∀ p ∈ l, ∃ dv σ bv, ReadsVal R p.1 dv ∧ EnvRep R p.2.1 σ ∧
    ∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.eval σ p.2.2 bv) ∧ (Derives W Δ' (.conv dv bv) ∨ Derives W Δ' (.conv bv dv))

theorem PendingOK.mono {G G' : Ghost} {Δ : Ctx} {R R' : Rd} {d d' : Nat} {l}
    (h : PendingOK G Δ R d l) (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hd : d ≤ d') :
    PendingOK G' Δ R' d' l := fun p hm => by
  obtain ⟨dv, σ, hdv, hσ, hdvB, hσB, hva, hea⟩ := h p hm
  exact ⟨dv, σ, hdv.mono hx, hσ.mono hx, CVal.Below.mono hd hdvB, CEnv.Below.mono hd hσB,
    by rw [hg.valOrigin hdv]; exact hva, by rw [hg.envOrigin hσ]; exact hea⟩

theorem PendingOK.sub {G : Ghost} {Δ : Ctx} {R : Rd} {d : Nat} {l l'}
    (h : PendingOK G Δ R d l) (hs : ∀ p ∈ l', p ∈ l) : PendingOK G Δ R d l' :=
  fun p hm => h p (hs p hm)

theorem PendingDone.mono {W : World} {T T' : LocalTable} {Δ : Ctx} {R R' : Rd} {l}
    (h : PendingDone W T Δ R l) (hg : LocalTable.Grows T T') (hx : StoreExtends R R') :
    PendingDone W T' Δ R' l := fun p hm => by
  obtain ⟨dv, σ, bv, hdv, hσ, hd⟩ := h p hm
  refine ⟨dv, σ, bv, hdv.mono hx, hσ.mono hx, fun Δ' hf => ?_⟩
  obtain ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  obtain ⟨h1, h2⟩ := hd _ hs
  exact ⟨h1.mono_locals he, h2.imp (fun h3 => h3.mono_locals he) (fun h3 => h3.mono_locals he)⟩

theorem packedKind_ne_false_ov {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok false) : k = k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true =>
    change scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true at hc
    unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hc
    have := Result.ok_injective hc
    cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)
  | false => simp at h

/-- A packed `Lam` read through the engine's view is a `Lam` node of the world. -/
private theorem packed_lam_node {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View}
    {e : U32} {p : scope_backend.PackedNode} (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hp : nbe.View.impl.packed vw e = ok p) (hk : p.kind = .Lam) : W.node e = some (.Lam p.a p.b) := by
  obtain ⟨nd, hW, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw e p hvw hp
  rw [hL hk] at hW; exact hW

/-- The deferred domain checks and the final type check of `check_value`. -/
private theorem check_value_pending_loop {W : World}
    (hEval : EvalFnSpec W nbe.Engine.eval) (hConv : ConvTypesSpec W nbe.Engine.conv_types)
    (t : U32) (ei : nbe.EnvId) (vt : nbe.V) :
    ∀ (iter : core.slice.iter.Iter (nbe.V × nbe.EnvId × U32)) (e : nbe.Engine)
      (out : _root_.Sum ((core.result.Result Bool nbe.Fail) × nbe.Engine)
        ((core.result.Result Bool nbe.Fail) × nbe.Engine)),
      nbe.Engine.check_value_binders_loop0_loop0 iter e t ei vt = ok out →
      ∀ (G : Ghost) (Δ : Ctx) (σ : CEnv) (τ : CVal),
        Inv W G Δ e → EnvRep (EngineRd e) ei σ → σ.Below e.d.val → (G.handles.env ei).Allows Δ →
        ReadsVal (EngineRd e) vt τ → τ.Below e.d.val → (G.handles.val vt).Allows Δ →
        PendingOK G Δ (EngineRd e) e.d.val (iter.slice.val.drop iter.i) →
        ∃ G', EnginePost W G Δ e (Sum.elim id id out).2 G' ∧
          ((Sum.elim id id out).1 = .Ok true →
            PendingDone W G'.locals Δ (EngineRd (Sum.elim id id out).2)
              (iter.slice.val.drop iter.i) ∧
            ∃ tv, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
              Derives W Δ' (.eval σ t tv) ∧
                (Derives W Δ' (.conv τ tv) ∨ Derives W Δ' (.conv tv τ))) ∧
          ∀ f, (Sum.elim id id out).1 = .Err f → FailureIn W G' Δ (Sum.elim id id out).2 f := by
  partial_induct nbe.Engine.check_value_binders_loop0_loop0
  intro loop ih iter e out h G Δ σ τ hinv hrep hσB hei hvt hτB hvtA hpend
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    rcases ht : iter.slice.val[iter.i] with ⟨dv, denv, b1⟩
    have htS : iter.slice[iter.i]'hlt = (dv, denv, b1) := ht
    rw [htS] at h
    rw [ht] at hdrop
    obtain ⟨dvC, σd, hdvR, hσdR, hdvB, hσdB, hdvA, hdA⟩ :=
      hpend (dv, denv, b1) (by rw [hdrop]; exact List.mem_cons_self ..)
    obtain ⟨⟨r, e3⟩, hev, h⟩ := bind_eq_ok h
    obtain ⟨G3, hp3, hevOut⟩ := hEval hinv hσdR hσdB hdA hev
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G3, hp3, (fun hc => by cases hc), (fun _ hf => by cases hf; receipt)⟩
    | Ok val =>
      obtain ⟨bv, hvalR, hvalSc, hvalUs, hvalEv⟩ := hevOut
      obtain ⟨⟨r1, e4⟩, hcv, h⟩ := bind_eq_ok h
      have hdA3 : (evalOrigin W Δ G3.handles denv b1).Allows Δ :=
        evalOrigin_allows_of_env (by rw [hp3.ghost.envOrigin hσdR]; exact hdA)
      have hvalA : (G3.handles.val val).Allows Δ := hvalUs Δ hdA3
      have hdvA3 : (G3.handles.val dv).Allows Δ := by rw [hp3.ghost.valOrigin hdvR]; exact hdvA
      have hbvB : bv.Below e3.d.val := by rw [hp3.sameD]; exact hvalSc e.d.val hσdB
      have hdvB3 : dvC.Below e3.d.val := by rw [hp3.sameD]; exact hdvB
      obtain ⟨G4, hp4, hcvOut⟩ := hConv hp3.inv (hdvR.mono hp3.ext) hvalR hdvB3 hbvB hdvA3 hvalA hcv
      cases r1 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G4, hp3.trans hp4, (fun hc => by cases hc), (fun _ hf => by cases hf; receipt)⟩
      | Ok ok1 =>
        cases ok1 with
        | false =>
          cases Result.ok_injective h
          exact ⟨G4, hp3.trans hp4, (fun hc => by cases hc), (fun _ hf => by cases hf)⟩
        | true =>
          have hp34 := hp3.trans hp4
          obtain ⟨G5, hp5, hout, hfail⟩ := ih _ _ _ h G4 Δ σ τ hp34.inv
            (hrep.mono hp34.ext) (by rw [hp34.sameD]; exact hσB)
            (by rw [hp34.ghost.envOrigin hrep]; exact hei) (hvt.mono hp34.ext)
            (by rw [hp34.sameD]; exact hτB) (by rw [hp34.ghost.valOrigin hvt]; exact hvtA)
            ((hpend.sub (fun p hm => by rw [hdrop]; exact List.mem_cons_of_mem _ hm)).mono
              hp34.ext hp34.ghost (by rw [hp34.sameD]))
          refine ⟨G5, hp34.trans hp5, fun hOk => ?_, hfail⟩
          obtain ⟨hdone, tv, htv⟩ := hout hOk
          refine ⟨?_, tv, htv⟩
          rw [hdrop]
          intro p hm
          rcases List.mem_cons.mp hm with rfl | hm
          · have hgrow : LocalTable.Grows G3.locals G5.locals :=
              fun c' i' l' hl => hp5.ghost.locals c' i' l' (hp4.ghost.locals c' i' l' hl)
            have hjoin : ((G3.handles.val dv).join (G3.handles.val val)).Allows Δ :=
              (LocalOrigin.join_allows_refines hdvA3 hvalA).1
            have hcvEv := ConversionEvidence.replay (hcvOut rfl) hjoin
            refine ⟨dvC, σd, bv, hdvR.mono (hp34.ext.trans hp5.ext),
              hσdR.mono (hp34.ext.trans hp5.ext), fun Δ' hf => ⟨?_, ?_⟩⟩
            · exact replay_mono hgrow (Evidence.replay hvalEv hdA3) Δ' hf
            · exact replay_conv_mono hp5.ghost.locals hcvEv Δ' hf
          · exact hdone p hm
  · rename_i hnlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hdropNil : iter.slice.val.drop iter.i = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.len] at hnlt; omega)
    obtain ⟨⟨r, e3⟩, hev, h⟩ := bind_eq_ok h
    obtain ⟨G3, hp3, hevOut⟩ := hEval hinv hrep hσB hei hev
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G3, hp3, (fun hc => by cases hc), (fun _ hf => by cases hf; receipt)⟩
    | Ok val =>
      obtain ⟨tv, hvalR, hvalSc, hvalUs, hvalEv⟩ := hevOut
      obtain ⟨⟨r1, e4⟩, hcv, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hiA : (evalOrigin W Δ G3.handles ei t).Allows Δ :=
        evalOrigin_allows_of_env (by rw [hp3.ghost.envOrigin hrep]; exact hei)
      have hvalA : (G3.handles.val val).Allows Δ := hvalUs Δ hiA
      have hvtA3 : (G3.handles.val vt).Allows Δ := by rw [hp3.ghost.valOrigin hvt]; exact hvtA
      obtain ⟨G4, hp4, hcvOut⟩ := hConv hp3.inv (hvt.mono hp3.ext) hvalR
        (by rw [hp3.sameD]; exact hτB) (by rw [hp3.sameD]; exact hvalSc e.d.val hσB) hvtA3 hvalA hcv
      refine ⟨G4, hp3.trans hp4, fun hOk => ?_, fun f hf => by cases (show r1 = .Err f from hf); receipt⟩
      change r1 = .Ok true at hOk
      subst hOk
      refine ⟨(by rw [hdropNil]; intro p hm; cases hm), tv, fun Δ' hf => ⟨?_, ?_⟩⟩
      · exact replay_mono hp4.ghost.locals (Evidence.replay hvalEv hiA) Δ' hf
      · exact ConversionEvidence.replay (hcvOut rfl) (LocalOrigin.join_allows_refines hvtA3 hvalA).1 Δ' hf


private theorem engine_withD_withD (x : nbe.Engine) (a b : U32) :
    { { x with d := a } with d := b } = { x with d := b } := by
  cases x; rfl

private theorem grows_of_post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (hp : EnginePost W G Δ en en' G') : LocalTable.Grows G.locals G'.locals :=
  fun c i l h => hp.ghost.locals c i l h

private theorem LocalTable.Grows.trans' {T T' T'' : LocalTable} (h1 : LocalTable.Grows T T')
    (h2 : LocalTable.Grows T' T'') : LocalTable.Grows T T'' :=
  fun c i l h => h2 c i l (h1 c i l h)

private theorem check_value_domain {W : World} {G : Ghost} {Δ : Ctx} {σ : CEnv}
    {e : nbe.Engine} {ei : nbe.EnvId} {b : Bool} {a b1 : U32}
    {s1' : Sum Unit nbe.Engine} {s2 : Sum nbe.Engine (core.result.Result Bool nbe.Fail × nbe.Engine)}
    (hInfer : InferSpec W nbe.Engine.infer) (hSSL : SourceSortLevelSpec W nbe.Engine.source_sort_level)
    (hinv : Inv W G Δ e) (hrep : EnvRep (EngineRd e) ei σ) (hσB : σ.Below e.d.val)
    (hei : (G.handles.env ei).Allows Δ)
    (hs1' : (if b then if a != b1 then ok (.inl ()) else ok (.inr e) else ok (.inl ())) = ok s1')
    (hs2 : (match (generalizing := false) s1' with
      | .inl _ => do
        let (r, e2) ← nbe.Engine.infer e true ei a
        match r with
        | .Ok val =>
          let (r1, e3) ← nbe.Engine.source_sort_level e2 val ei a
          match r1 with
          | .Ok _ => ok (.inl e3)
          | .Err f => ok (.inr (.Err f, e3))
        | .Err f => ok (.inr (.Err f, e2))
      | .inr e1 => ok (.inl e1)) = ok s2) :
    match s2 with
    | .inl e2' => ∃ G2', EnginePost W G Δ e e2' G2' ∧
        ((b = true ∧ a = b1) ∨
          (¬ (b = true ∧ a = b1) ∧ ∃ dt u, ∀ Δ', ScopeFrame G2'.locals Δ Δ' →
            Derives W Δ' (.infer .full σ a dt) ∧ Derives W Δ' (.whnf dt (.sort u))))
    | .inr t => ∃ G2', EnginePost W G Δ e t.2 G2' ∧ t.1 ≠ .Ok true ∧
        ∀ f, t.1 = .Err f → FailureIn W G2' Δ t.2 f := by
  by_cases hskip : b = true ∧ a = b1
  · obtain ⟨rfl, rfl⟩ := hskip
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1'
    cases Result.ok_injective hs1'
    cases Result.ok_injective hs2
    exact ⟨G, EnginePost.refl hinv, .inl ⟨rfl, rfl⟩⟩
  · have hs1Eq : s1' = .inl () := by
      cases b with
      | false => simpa using hs1'.symm
      | true =>
        have hab : a ≠ b1 := fun hc => hskip ⟨rfl, hc⟩
        simp only [↓reduceIte, bne_iff_ne, ne_eq, hab, not_false_eq_true] at hs1'
        exact (Result.ok_injective hs1').symm
    subst hs1Eq
    dsimp only at hs2
    obtain ⟨⟨r, e2⟩, hinf, hs2⟩ := bind_eq_ok hs2
    obtain ⟨G2, hp2, hinfOut⟩ := hInfer hinv hrep hσB hei hinf
    cases r with
    | Err _ =>
      cases Result.ok_injective hs2
      exact ⟨G2, hp2, (fun hc => by cases hc), (fun _ hf => by cases hf; exact hinfOut)⟩
    | Ok val =>
      obtain ⟨dt, hvalR, hvalSc, hvalUs, hvalEv⟩ := hinfOut
      have hvalEv' : ScopedEvidence W G2 (evalOrigin W Δ G.handles ei a) Δ.scope
          (.infer .full σ a dt) := hvalEv
      obtain ⟨⟨r1, e3⟩, hssl, hs2⟩ := bind_eq_ok hs2
      have haA : (evalOrigin W Δ G.handles ei a).Allows Δ := evalOrigin_allows_of_env hei
      obtain ⟨G3, hp3, hsslOut⟩ := hSSL hp2.inv hvalR
        (by rw [hp2.sameD]; exact hvalSc _ hσB) (hvalUs Δ haA)
        (EnvAt.post hp2 ⟨σ, hrep, hσB, hei⟩) (infer_out_node (check := true) haA hvalEv) hssl
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs2
        exact ⟨G3, hp2.trans hp3, (fun hc => by cases hc), (fun _ hf => by cases hf; exact hsslOut)⟩
      | Ok l =>
        cases Result.ok_injective hs2
        obtain ⟨u, _, hwh⟩ := hsslOut
        refine ⟨G3, hp2.trans hp3, .inr ⟨hskip, dt, u, fun Δ' hf => ⟨?_, ?_⟩⟩⟩
        · exact replay_mono hp3.ghost.locals
            (ScopedEvidence.replay hp2.inv.frame.scopeEntry hvalEv' haA) Δ' hf
        · exact Evidence.replay hwh (hvalUs Δ haA) Δ' hf

/-- The binder loop of `check_value`: descending a `Lam`/`Pi` pair, checking
the domain unless both sides share it, deferring differing domains, and at the bottom inferring
the body and running the deferred checks. -/
private theorem check_value_loop {W : World}
    (hEval : EvalFnSpec W nbe.Engine.eval) (hInfer : InferSpec W nbe.Engine.infer)
    (hSSL : SourceSortLevelSpec W nbe.Engine.source_sort_level)
    (hConv : ConvTypesSpec W nbe.Engine.conv_types) :
    ∀ (e : nbe.Engine) (i i1 sd : U32) (ei : nbe.EnvId) (b : Bool)
      (sv : smallvec.SmallVec (Array (nbe.V × nbe.EnvId × U32) 8#usize) (nbe.V × nbe.EnvId × U32))
      (ei2 : nbe.EnvId) (e1 : env.Environment) (c : synthetic.Context)
      (out : (core.result.Result Bool nbe.Fail) × nbe.Engine),
      nbe.Engine.check_value_binders_loop0 e i i1 sd ei b sv ei2 e1 c = ok out →
      ∀ (G : Ghost) (Δ : Ctx) (σ : CEnv),
        Inv W G Δ e → EnvRep (EngineRd e) ei σ → σ.Below e.d.val → (G.handles.env ei).Allows Δ →
        PendingOK G Δ (EngineRd e) e.d.val sv.data.val →
        ∃ G', EnginePost W G Δ e { out.2 with d := e.d } G' ∧
          (out.1 = .Ok true →
            PendingDone W G'.locals Δ (EngineRd out.2) sv.data.val ∧
            ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue b σ i i1)) ∧
          ∀ f, out.1 = .Err f → FailureIn W G' Δ { out.2 with d := e.d } f := by
  partial_induct nbe.Engine.check_value_binders_loop0
  intro loop ih e i i1 sd ei b sv ei2 e1 c out h G Δ σ hinv hrep hσB hei hpend
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨pv, hpv, h⟩ := bind_eq_ok h
  obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
  obtain ⟨pt, hpt, h⟩ := bind_eq_ok h
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  obtain ⟨bk, hbk, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsc := hinv.frame.scopeEntry
  cases s with
  | inl u =>
    -- No `Lam`/`Pi` pair: infer the value, then run the deferred checks and the type check.
    obtain ⟨⟨r, e2⟩, hinf, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hinfOut⟩ := hInfer hinv hrep hσB hei hinf
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, hp2.withD_self, (fun hc => by cases hc), (fun _ hf => by cases hf; exact hinfOut)⟩
    | Ok val =>
      obtain ⟨τ, hvalR, hvalSc, hvalUs, hvalEv⟩ := hinfOut
      have hvalEv' : ScopedEvidence W G2 (evalOrigin W Δ G.handles ei i) Δ.scope
          (.infer .full σ i τ) := hvalEv
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
        core.slice.Slice.iter at hiter
      cases Result.ok_injective hiter
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hiA : (evalOrigin W Δ G.handles ei i).Allows Δ := evalOrigin_allows_of_env hei
      obtain ⟨G3, hp3, hout, hfail⟩ := check_value_pending_loop hEval hConv _ _ _ _ _ _
        hs1 G2 Δ σ τ hp2.inv (hrep.mono hp2.ext) (by rw [hp2.sameD]; exact hσB)
        (by rw [hp2.ghost.envOrigin hrep]; exact hei) hvalR (by rw [hp2.sameD]; exact hvalSc _ hσB)
        (hvalUs Δ hiA) (hpend.mono hp2.ext hp2.ghost (by rw [hp2.sameD]))
      have hout' : out = Sum.elim id id s1 := by
        cases s1 <;> exact (Result.ok_injective h).symm
      subst hout'
      refine ⟨G3, (hp2.trans hp3).withD_self, fun hOk => ?_, hfail⟩
      obtain ⟨hdone, tv, htv⟩ := hout hOk
      refine ⟨hdone, fun Δ' hf => ?_⟩
      have hinfD := replay_mono hp3.ghost.locals
        (ScopedEvidence.replay hp2.inv.frame.scopeEntry hvalEv' hiA) Δ' hf
      rcases (htv Δ' hf).2 with hc | hc
      · exact .checkValueBase (dir := true) hinfD (htv Δ' hf).1 (fun _ => hc) (fun hd => by cases hd)
      · exact .checkValueBase (dir := false) hinfD (htv Δ' hf).1 (fun hd => by cases hd) (fun _ => hc)
  | inr s1 =>
    split at hs
    · cases Result.ok_injective hs
    rename_i hbkF
    have hbkF' : bk = false := by simpa using hbkF
    subst hbkF'
    have hpvK : pv.kind = .Lam := packedKind_ne_false_ov (by cases Result.ok_injective hpk; exact hbk)
    obtain ⟨pk1, hpk1, hs⟩ := bind_eq_ok hs
    obtain ⟨bk1, hbk1, hs⟩ := bind_eq_ok hs
    split at hs
    · cases Result.ok_injective hs
    rename_i hbk1F
    have hbk1F' : bk1 = false := by simpa using hbk1F
    subst hbk1F'
    have hptK : pt.kind = .Pi := packedKind_ne_false_ov (by cases Result.ok_injective hpk1; exact hbk1)
    obtain ⟨⟨a, body⟩, hbin, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨b1, tb⟩, hbin1, hs⟩ := bind_eq_ok hs
    unfold scope_backend.PackedNode.binary at hbin hbin1
    obtain ⟨hpa, hpb⟩ := Prod.mk.inj (Result.ok_injective hbin)
    obtain ⟨hta, htb⟩ := Prod.mk.inj (Result.ok_injective hbin1)
    have hWn : W.node i = some (.Lam a body) := by
      rw [← hpa, ← hpb]; exact packed_lam_node hinv hvw hpv hpvK
    have hWn1 : W.node i1 = some (.Pi b1 tb) := by
      rw [← hta, ← htb]; exact packed_pi_node hinv hvw2 hpt hptK
    obtain ⟨i3, _, hs⟩ := bind_eq_ok hs
    obtain ⟨i4, _, hs⟩ := bind_eq_ok hs
    split at hs
    · -- Depth limit exceeded.
      obtain ⟨⟨fd, ed⟩, hfd, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      dsimp only at h
      cases Result.ok_injective h
      have hpF := EnginePost.of_fail_depth_limit hinv hfd
      exact ⟨G, hpF.withD_self, (fun hc => by cases hc), (fun _ hf => by cases hf; exact FailureIn.of_plain (fun f hf => fail_depth_limit_plain hfd f hf))⟩
    · obtain ⟨s1', hs1', hs⟩ := bind_eq_ok hs
      obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
      have hdomOut := check_value_domain (b := b) (a := a) (b1 := b1) hInfer hSSL hinv hrep hσB hei hs1' hs2
      cases s2 with
      | inr t =>
        obtain ⟨G2, hp2, hne, hfail⟩ := hdomOut
        cases Result.ok_injective hs
        dsimp only at h
        cases Result.ok_injective h
        exact ⟨G2, hp2.withD_self, fun hOk => absurd hOk hne, hfail⟩
      | inl e2' =>
        obtain ⟨G2, hp2, hdom⟩ := hdomOut
        dsimp only at hs
        obtain ⟨⟨r, e3⟩, hev, hs⟩ := bind_eq_ok hs
        have heiA2 : (G2.handles.env ei).Allows Δ := by rw [hp2.ghost.envOrigin hrep]; exact hei
        obtain ⟨G3, hp3, hevOut⟩ := hEval hp2.inv (hrep.mono hp2.ext)
          (by rw [hp2.sameD]; exact hσB) heiA2 hev
        have hp23 := hp2.trans hp3
        cases r with
        | Err _ =>
          cases Result.ok_injective hs
          dsimp only at h
          cases Result.ok_injective h
          exact ⟨G3, hp23.withD_self, (fun hc => by cases hc), (fun _ hf => by cases hf; exact hevOut)⟩
        | Ok val =>
          obtain ⟨dv, hvalR, hvalSc, hvalUs, hvalEv⟩ := hevOut
          obtain ⟨⟨b2, sv1⟩, hpush, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨x, e4⟩, hfr, hs⟩ := bind_eq_ok hs
          obtain ⟨i5, hi5, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨ei1, e5⟩, hext, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          dsimp only at h
          have haA3 : (evalOrigin W Δ G3.handles ei a).Allows Δ :=
            evalOrigin_allows_of_env (by rw [hp23.ghost.envOrigin hrep]; exact hei)
          have hvalA : (G3.handles.val val).Allows Δ := hvalUs Δ haA3
          have hσk : σ.Below e3.d.val := by rw [hp23.sameD]; exact hσB
          have hdvk : dv.Below e3.d.val := hvalSc _ hσk
          obtain ⟨G4, hp4, hxR, hGx⟩ := Inv.of_fresh hp3.inv hvalR hfr
          have hpA := hp23.trans hp4
          have hi5v : i5.val = e3.d.val + 1 := by
            rw [← Result.ok_injective hi5]
            change (e4.d.wrapping_add 1#u32).val = _
            rw [hp4.sameD]
            exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr)
          have hxA : (G4.handles.val x).Allows Δ := by rw [hGx]; exact hvalA
          have heiA4 : (G4.handles.env ei).Allows Δ := by rw [hpA.ghost.envOrigin hrep]; exact hei
          obtain ⟨G5, hp5, hrep5, hGe5⟩ := Inv.of_extend (Inv.withD hp4.inv i5)
            (hrep.mono hpA.ext) hxR heiA4 hxA hext
          have hd5 : e5.d = i5 := hp5.sameD
          have hsv1 : (a ≠ b1 ∧ b2 = false ∧ sv1.data.val = sv.data.val ++ [(val, ei, b1)]) ∨
              (a = b1 ∧ b2 = b ∧ sv1 = sv) := by
            by_cases hab : a = b1
            · subst hab
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpush
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
              exact .inr ⟨rfl, rfl, rfl⟩
            · simp only [bne_iff_ne, ne_eq, hab, not_false_eq_true, ↓reduceIte] at hpush
              obtain ⟨sv2, hsv2, hpush⟩ := bind_eq_ok hpush
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
              unfold smallvec.SmallVec.push at hsv2
              obtain ⟨dat, hdat, hsv2⟩ := bind_eq_ok hsv2
              cases Result.ok_injective hsv2
              exact .inl ⟨hab, rfl, vec_push_val' hdat⟩
          have hxB : (CVal.rigidVar e3.d.val dv).Below e5.d.val := by
            rw [hd5, hi5v]
            exact .neutral (.rigid (by omega) (CVal.Below.mono (by omega) hdvk))
              (fun _ hm => by cases hm)
          have hσ5 : (σ.push (CVal.rigidVar e3.d.val dv)).Below e5.d.val :=
            CEnv.Below.push (CEnv.Below.mono (by rw [hd5, hi5v]; omega) hσk) hxB
          have hei5 : (G5.handles.env ei1).Allows Δ :=
            hGe5 Δ (LocalOrigin.join_allows_refines heiA4 hxA).1
          have hx5 : StoreExtends (EngineRd e) (EngineRd e5) := hpA.ext.trans hp5.ext
          have hg5 : GhostExtends G G5 (EngineRd e) := hpA.ghost.trans hp5.ghost hpA.ext
          have hle5 : e.d.val ≤ e5.d.val := by
            rw [hd5, hi5v, hp23.sameD]; omega
          have hpend5 : PendingOK G5 Δ (EngineRd e5) e5.d.val sv1.data.val := by
            have hold := hpend.mono hx5 hg5 hle5
            rcases hsv1 with ⟨_, _, hsvEq⟩ | ⟨_, _, rfl⟩
            · intro p hm
              rw [hsvEq] at hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hold p hm
              · rw [List.mem_singleton] at hm
                subst hm
                have hx35 : StoreExtends (EngineRd e3) (EngineRd e5) := hp4.ext.trans hp5.ext
                have hg35 : GhostExtends G3 G5 (EngineRd e3) := hp4.ghost.trans hp5.ghost hp4.ext
                exact ⟨dv, σ, hvalR.mono hx35, hrep.mono (hp23.ext.trans hx35),
                  CVal.Below.mono (by rw [hd5, hi5v]; omega) hdvk,
                  CEnv.Below.mono (by rw [hd5, hi5v]; omega) hσk,
                  by rw [hg35.valOrigin hvalR]; exact hvalA,
                  by rw [hg5.envOrigin hrep]; exact hei⟩
            · exact hold
          obtain ⟨G6, hp6, hout, hfail⟩ := ih _ _ _ _ _ _ _ _ _ _ _ h G5 Δ _ hp5.inv hrep5 hσ5 hei5 hpend5
          have hfin := EnginePost.trans_withD hpA (hp5.trans hp6)
          rw [engine_withD_withD] at hfin
          refine ⟨G6, hfin, fun hOk => ?_, hfail⟩
          obtain ⟨hdone1, hcv⟩ := hout hOk
          have hg26 : LocalTable.Grows G2.locals G6.locals :=
            ((grows_of_post hp3).trans' (grows_of_post hp4)).trans'
              ((grows_of_post hp5).trans' (grows_of_post hp6))
          have hg36 : LocalTable.Grows G3.locals G6.locals :=
            (grows_of_post hp4).trans' ((grows_of_post hp5).trans' (grows_of_post hp6))
          have hevD := replay_mono hg36 (Evidence.replay hvalEv haA3)
          have hσk' : σ.Below e3.d.val := hσk
          have hR6 : StoreExtends (EngineRd e3) (EngineRd out.2) :=
            (hp4.ext.trans hp5.ext).trans hp6.ext
          rcases hsv1 with ⟨hab, rfl, hsvEq⟩ | ⟨rfl, hb2, rfl⟩
          · -- Differing domains: the deferred check supplies the domain conversion.
            have hdoneNew := hdone1 (val, ei, b1) (by rw [hsvEq]; simp)
            obtain ⟨dv', σ', bv, hdvR', hσR', hd⟩ := hdoneNew
            have hdvEq : dv' = dv := Reads.functional hdvR' (hvalR.mono hR6)
            have hσEq : σ' = σ := Reads.functional hσR' (hrep.mono (hp23.ext.trans hR6))
            subst dv'; subst σ'
            refine ⟨fun p hm => hdone1 p (by rw [hsvEq]; exact List.mem_append_left _ hm),
              fun Δ' hf => ?_⟩
            rcases hdom with ⟨_, hab'⟩ | ⟨_, dt, u, hdomD⟩
            · exact absurd hab' hab
            · have hdD : Derives W Δ' (.infer .full σ a dt) ∧ Derives W Δ' (.whnf dt (.sort u)) := by
                obtain ⟨hs', he⟩ := ScopeFrame.shrink hg26 hf
                obtain ⟨h1, h2⟩ := hdomD _ hs'
                exact ⟨h1.mono_locals he, h2.mono_locals he⟩
              rcases (hd Δ' hf).2 with hc | hc
              · exact .checkValueLamDiff (dir := true) hWn hWn1 (.inr hab) hdD.1 hdD.2
                  (hevD Δ' hf) (hd Δ' hf).1 (fun _ => hc) (fun hd' => by cases hd') hσk' hdvk
                  (hcv Δ' hf)
              · exact .checkValueLamDiff (dir := false) hWn hWn1 (.inr hab) hdD.1 hdD.2
                  (hevD Δ' hf) (hd Δ' hf).1 (fun hd' => by cases hd') (fun _ => hc) hσk' hdvk
                  (hcv Δ' hf)
          · -- Shared domain node.
            rw [hb2] at hcv
            refine ⟨hdone1, fun Δ' hf => ?_⟩
            rcases hdom with ⟨rfl, _⟩ | ⟨hns, dt, u, hdomD⟩
            · exact .checkValueLamSame hWn hWn1 (hevD Δ' hf) hσk' hdvk (hcv Δ' hf)
            · have hbF : b = false := by
                cases b with
                | false => rfl
                | true => exact absurd ⟨rfl, rfl⟩ hns
              subst hbF
              have hdD : Derives W Δ' (.infer .full σ a dt) ∧ Derives W Δ' (.whnf dt (.sort u)) := by
                obtain ⟨hs', he⟩ := ScopeFrame.shrink hg26 hf
                obtain ⟨h1, h2⟩ := hdomD _ hs'
                exact ⟨h1.mono_locals he, h2.mono_locals he⟩
              exact .checkValueLamDiff (dir := true) hWn hWn1 (.inl rfl) hdD.1 hdD.2
                (hevD Δ' hf) (hevD Δ' hf) (fun _ => .convRefl) (fun hd' => by cases hd')
                hσk' hdvk (hcv Δ' hf)

/-- `Engine::check_value`: a successful check of `value` against `ty` in the
root environment is a scoped `checkValue` derivation, replayable in every frame of the engine's
checking scope and local context. -/
theorem check_value_sound (W : World)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {value ty : U32}
    {r : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.check_value en value ty = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (r = .Ok true →
        ScopedEvidence W G' (.dependent Δ.context) Δ.scope (.checkValue true CEnv.empty value ty)) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ en' f := by
  have hc := core_fixpoint_contract W
  have hEval : EvalFnSpec W nbe.Engine.eval := engine_eval_sound W
  have hInfer : InferSpec W nbe.Engine.infer := engine_infer_sound W
  have hConv : ConvTypesSpec W nbe.Engine.conv_types := engine_conv_types_sound W
  have hSSL : SourceSortLevelSpec W nbe.Engine.source_sort_level :=
    Proof.Core.source_sort_level.eq_functions ▸ hc.source_sort_level
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [hinv.cache.substRootsOrigin.1]; trivial
  have hrootB : CEnv.empty.Below en.d.val := CEnv.Below.root
  unfold nbe.Engine.check_value at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  obtain ⟨bl, hbl, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    split at hs
    · cases Result.ok_injective hs
    obtain ⟨vw1, _, hs⟩ := bind_eq_ok hs
    obtain ⟨pn1, _, hs⟩ := bind_eq_ok hs
    obtain ⟨pk1, _, hs⟩ := bind_eq_ok hs
    obtain ⟨bl1, _, hs⟩ := bind_eq_ok hs
    split at hs
    · cases Result.ok_injective hs
    obtain ⟨⟨res, e1⟩, hcvb, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    dsimp only at h
    cases Result.ok_injective h
    unfold nbe.Engine.check_value_binders at hcvb
    obtain ⟨doms, hdoms, hl⟩ := bind_eq_ok hcvb
    cases Result.ok_injective hdoms
    obtain ⟨G', hp, hout, hfail⟩ := check_value_loop hEval hInfer hSSL hConv _ _ _ _ _ _ _ _ _ _ _ hl G Δ
      CEnv.empty hinv hroot hrootB hrootA (fun p hm => by cases (show p ∈ ([] : List (nbe.V × nbe.EnvId × U32)) from hm))
    refine ⟨G', hp, fun hOk => ScopedEvidence.of_replay hp.inv.frame.scopeEntry (hout hOk).2, hfail⟩
  | inl u =>
    dsimp only at h
    obtain ⟨⟨r1, e1⟩, hinf, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hinfOut⟩ := hInfer hinv hroot hrootB hrootA hinf
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨G1, hp1, (fun hc => by cases hc), (fun _ hf => by cases hf; receipt)⟩
    | Ok val =>
      obtain ⟨τ, hvalR, hvalSc, hvalUs, hvalEv⟩ := hinfOut
      have hvalEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles nbe.ROOT value) Δ.scope
          (.infer .full CEnv.empty value τ) := hvalEv
      have hvA : (evalOrigin W Δ G.handles nbe.ROOT value).Allows Δ := evalOrigin_allows_of_env hrootA
      obtain ⟨⟨r2, e2⟩, hev, h⟩ := bind_eq_ok h
      have hrootA1 : (G1.handles.env nbe.ROOT).Allows Δ := by
        rw [hp1.ghost.envOrigin hroot]; exact hrootA
      obtain ⟨G2, hp2, hevOut⟩ := hEval hp1.inv (hroot.mono hp1.ext) CEnv.Below.root hrootA1 hev
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨G2, hp1.trans hp2, (fun hc => by cases hc), (fun _ hf => by cases hf; receipt)⟩
      | Ok val1 =>
        obtain ⟨tv, htvR, htvSc, htvUs, htvEv⟩ := hevOut
        have htA : (evalOrigin W Δ G2.handles nbe.ROOT ty).Allows Δ :=
          evalOrigin_allows_of_env (by rw [(hp1.trans hp2).ghost.envOrigin hroot]; exact hrootA)
        have hvalA2 : (G2.handles.val val).Allows Δ := by
          rw [hp2.ghost.valOrigin hvalR]; exact hvalUs Δ hvA
        obtain ⟨G3, hp3, hcvOut⟩ := engine_conv_types_sound W hp2.inv (hvalR.mono hp2.ext) htvR
          (by rw [hp2.sameD, hp1.sameD]; exact hvalSc _ CEnv.Below.root)
          (by rw [hp2.sameD, hp1.sameD]; exact htvSc _ CEnv.Below.root)
          hvalA2 (htvUs Δ htA) h
        refine ⟨G3, (hp1.trans hp2).trans hp3, fun hOk => ?_, fun f hf => by subst hf; receipt⟩
        subst hOk
        have hcv := ConversionEvidence.replay (hcvOut rfl)
          (LocalOrigin.join_allows_refines hvalA2 (htvUs Δ htA)).1
        have hg13 : LocalTable.Grows G1.locals G3.locals :=
          (grows_of_post hp2).trans' (grows_of_post hp3)
        refine ScopedEvidence.of_replay (hp1.trans hp2 |>.trans hp3).inv.frame.scopeEntry
          (fun Δ' hf => ?_)
        have hinfD := replay_mono hg13 (ScopedEvidence.replay hp1.inv.frame.scopeEntry hvalEv' hvA) Δ' hf
        have hevD := replay_mono hp3.ghost.locals (Evidence.replay htvEv htA) Δ' hf
        rcases hcv Δ' hf with hc | hc
        · exact .checkValueBase (dir := true) hinfD hevD (fun _ => hc) (fun hd => by cases hd)
        · exact .checkValueBase (dir := false) hinfD hevD (fun hd => by cases hd) (fun _ => hc)


/-! ### 5. `Engine::check_telescope` -/

/-- Frames of `Δ`'s checking scope current under `T` that origin `o` allows. -/
def OFrame (T : LocalTable) (Δ : Ctx) (o : LocalOrigin) (Δ' : Ctx) : Prop :=
  FrameCurrent Δ' T ∧ Δ'.params = Δ.params ∧ Δ'.scope = Δ.scope ∧ Δ'.unsafe_ = Δ.unsafe_ ∧
    Δ'.partial_ = Δ.partial_ ∧ o.Allows Δ'

theorem OFrame.shrink {T T' : LocalTable} {Δ Δ' : Ctx} {o : LocalOrigin}
    (hg : LocalTable.Grows T T') (h : OFrame T' Δ o Δ') :
    OFrame T Δ o { Δ' with locals := T Δ'.context } ∧ LocalsExtends (T Δ'.context) Δ'.locals :=
  ⟨⟨fun _ => rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by cases o <;> exact h.2.2.2.2.2⟩,
   fun i l hl => by rw [h.1 i]; exact hg Δ'.context i l hl⟩

theorem Evidence.oreplay {W : World} {T T' : LocalTable} {o o' : LocalOrigin} {Δ : Ctx} {f : Form}
    (h : Evidence W T o' f) (href : o'.Refines o) (hg : LocalTable.Grows T T') :
    ∀ Δ', OFrame T' Δ o Δ' → Derives W Δ' f := fun _ hf =>
  let ⟨hs, he⟩ := OFrame.shrink hg hf
  (h _ hs.1 (href _ hs.2.2.2.2.2)).mono_locals he

theorem ScopedEvidence.oreplay {W : World} {G : Ghost} {T' : LocalTable} {o o' : LocalOrigin}
    {Δ : Ctx} {f : Form}
    (hsc : G.scopes Δ.scope = some ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩)
    (h : ScopedEvidence W G o' Δ.scope f) (href : o'.Refines o) (hg : LocalTable.Grows G.locals T') :
    ∀ Δ', OFrame T' Δ o Δ' → Derives W Δ' f := by
  obtain ⟨info, hinfo, hd⟩ := h
  have hEq : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ := Option.some.inj (hinfo.symm.trans hsc)
  subst hEq
  intro Δ' hf
  obtain ⟨⟨hcur, hp, hs, hu, hpa, hal⟩, he⟩ := OFrame.shrink hg hf
  exact (hd _ hcur hp hs hu hpa (href _ hal)).mono_locals he

theorem ScopedEvidence.of_oreplay {W : World} {G : Ghost} {o : LocalOrigin} {Δ : Ctx} {f : Form}
    (hsc : G.scopes Δ.scope = some ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩)
    (h : ∀ Δ', OFrame G.locals Δ o Δ' → Derives W Δ' f) :
    ScopedEvidence W G o Δ.scope f :=
  ⟨_, hsc, fun Δ' hcur hp hs hu hpa hal => h Δ' ⟨hcur, hp, hs, hu, hpa, hal⟩⟩

theorem foldr_take_last {α β : Type} (f : α → β → β) (b : β) (us : List α)
    (h : 0 < us.length) :
    (us.take (us.length - 1)).foldr f (f (us[us.length - 1]'(by omega)) b) = us.foldr f b := by
  have hne : us ≠ [] := List.ne_nil_of_length_pos h
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [List.foldr_append, List.dropLast_eq_take, List.getLast_eq_getElem]
  rfl

/-- The level fold at the end of `check_telescope_inner`: folding `imax`
from the innermost recorded domain sort outwards. -/
def TeleFoldSpec (W : World)
    (fold : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → nbe.Engine → U32 →
      Result (nbe.Engine × U32)) : Prop :=
  ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (self : nbe.Engine) (l : U32)
    (out : nbe.Engine × U32), fold iter self l = ok out →
    ∀ (G : Ghost) (Δ : Ctx) (us : List Lvl) (U : Lvl),
      Inv W G Δ self → iter.iter.i = 0 →
      List.Forall₂ (EngineRd self).LvlReads iter.iter.slice.val us →
      (EngineRd self).LvlReads l U →
      EnginePost W G Δ self out.1 G ∧ (EngineRd out.1).LvlReads out.2 (us.foldr Lvl.imax U)

private theorem tele_fold_body {W : World}
    {loop : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → nbe.Engine → U32 →
      Result (nbe.Engine × U32)}
    (ih : ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (self : nbe.Engine)
      (l : U32) (out : nbe.Engine × U32), loop iter self l = ok out →
      ∀ (G : Ghost) (Δ : Ctx) (us : List Lvl) (U : Lvl),
        Inv W G Δ self → iter.iter.i = 0 →
        List.Forall₂ (EngineRd self).LvlReads iter.iter.slice.val us →
        (EngineRd self).LvlReads l U →
        EnginePost W G Δ self out.1 G ∧ (EngineRd out.1).LvlReads out.2 (us.foldr Lvl.imax U))
    {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {self : nbe.Engine} {l : U32}
    {out : nbe.Engine × U32} {G : Ghost} {Δ : Ctx} {us : List Lvl} {U : Lvl}
    (hinv : Inv W G Δ self) (hi0 : iter.iter.i = 0)
    (hfor : List.Forall₂ (EngineRd self).LvlReads iter.iter.slice.val us)
    (hl : (EngineRd self).LvlReads l U)
    (h : (do
      let (o, iter1) ←
        core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
          (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) iter
      match o with
      | none => ok (self, l)
      | some l1 =>
        let (l2, u) ← term.Universes.imax self.s.u l1 l
        loop iter1 { self with s := { self.s with u } } l2) = ok out) :
    EnginePost W G Δ self out.1 G ∧ (EngineRd out.1).LvlReads out.2 (us.foldr Lvl.imax U) := by
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at hnext
  dsimp only [core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT] at hnext
  obtain ⟨⟨o1, it1⟩, hnb, hnext⟩ := bind_eq_ok hnext
  cases Result.ok_injective hnext
  unfold core.slice.iter.IteratorSliceIter.next_back at hnb
  have hlen : iter.iter.slice.val.length = us.length := hfor.length_eq
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    obtain ⟨⟨l2, u⟩, himax, h⟩ := bind_eq_ok h
    have hpos : 0 < us.length := by omega
    have hlast : (EngineRd self).LvlReads (iter.iter.slice.val[iter.iter.slice.val.length - 1]'(by omega))
        (us[us.length - 1]'(by omega)) := by
      have := hfor.get (i := us.length - 1) (by omega) (by omega)
      simpa [hlen] using this
    obtain ⟨hp1, hl2⟩ := Inv.of_univ_imax hinv hlast hl himax
    have hfor' : List.Forall₂ (EngineRd { self with s := { self.s with u := u } }).LvlReads
        (iter.iter.slice.val.take (iter.iter.slice.val.length - 1)) (us.take (us.length - 1)) := by
      rw [hlen]
      exact (List.forall₂_take (us.length - 1) hfor).imp (fun _ _ hr => hp1.ext.lvl hr)
    obtain ⟨hp2, hres⟩ := ih _ _ _ _ h G Δ (us.take (us.length - 1)) _ hp1.inv hi0
      (by simpa [Slice.from_val] using hfor') hl2
    refine ⟨hp1.trans hp2, ?_⟩
    rw [← foldr_take_last Lvl.imax U us hpos]
    exact hres
  · simp only [hlt, ↓reduceDIte] at hnb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    cases Result.ok_injective h
    have hnil : us = [] := by
      have : iter.iter.slice.val.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨EnginePost.refl hinv, hl⟩

private theorem tele_fold0_spec {W : World} : TeleFoldSpec W nbe.Engine.check_telescope_inner_loop0_loop0 := by
  intro iter self l out h
  revert h
  revert out l self iter
  partial_induct nbe.Engine.check_telescope_inner_loop0_loop0
  intro loop ih iter self l out h G Δ us U hinv hi0 hfor hl
  exact tele_fold_body ih hinv hi0 hfor hl h

theorem scopedEvidence_mono_origin' {W : World} {G : Ghost} {o₁ o₂ : LocalOrigin} {sc : Nat}
    {f : Form} (href : o₁.Refines o₂) (h : ScopedEvidence W G o₁ sc f) :
    ScopedEvidence W G o₂ sc f := by
  obtain ⟨info, hsc, hd⟩ := h
  exact ⟨info, hsc, fun Δ' hcur hp hsc' hu hpa hΔ' => hd Δ' hcur hp hsc' hu hpa (href Δ' hΔ')⟩

theorem evidence_mono_origin' {W : World} {T : LocalTable} {o₁ o₂ : LocalOrigin} {f : Form}
    (href : o₁.Refines o₂) (h : Evidence W T o₁ f) : Evidence W T o₂ f :=
  fun Δ' hcur hΔ' => h Δ' hcur (href Δ' hΔ')

theorem refines_trans {a b c : LocalOrigin} (h1 : a.Refines b) (h2 : b.Refines c) :
    a.Refines c := fun Δ h => h1 Δ (h2 Δ h)

theorem packedKind_eq_false_ov {k k' : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok false) : k ≠ k' := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  intro hk; subst hk
  cases k <;> exact absurd this (by decide)

theorem packedKind_ne_true_ov {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok true) : k ≠ k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true => simp at h
  | false => exact packedKind_eq_false_ov hc

theorem packed_meta_has_free_ov {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.has_free m = ok b) :
    scope_backend.PackedNode.has_free p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

theorem packed_meta_polymorphic_ov {p : scope_backend.PackedNode}
    {m : scope_backend.PackedMeta} {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.polymorphic m = ok b) :
    scope_backend.PackedNode.polymorphic p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

/-- A non-`Pi` node of the telescope: its type is inferred and sorted, and the recorded domain
sorts are folded around its level. -/
private theorem tele_leaf {W : World}
    (hInfer : InferSpec W nbe.Engine.infer)
    (hSSL : SourceSortLevelSpec W nbe.Engine.source_sort_level)
    {fold : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) → nbe.Engine → U32 →
      Result (nbe.Engine × U32)} (hfold : TeleFoldSpec W fold)
    {self : nbe.Engine} {e : U32} {env1 : nbe.EnvId}
    {sorts : smallvec.SmallVec (Array U32 8#usize) U32}
    {out : (core.result.Result U32 nbe.Fail) × nbe.Engine}
    {G : Ghost} {Δ : Ctx} {σ : CEnv} {o : LocalOrigin} {us : List Lvl}
    (hnotPi : ∀ dom body, W.node e ≠ some (.Pi dom body))
    (hinv : Inv W G Δ self) (hrep : EnvRep (EngineRd self) env1 σ) (hσB : σ.Below self.d.val)
    (hei : (G.handles.env env1).Allows Δ)
    (hoR : (evalOrigin W Δ G.handles env1 e).Refines o)
    (hfor : List.Forall₂ (EngineRd self).LvlReads sorts.data.val us)
    (h : (do
      let (r, self1) ← nbe.Engine.infer self true env1 e
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2) ← nbe.Engine.source_sort_level self1 val env1 e
        match r1 with
        | core.result.Result.Ok val1 =>
          let s ←
            smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
              (ArrayT8.Insts.SmallvecArray U32) sorts
          let i ← core.slice.Slice.iter s
          let iter ←
            core.iter.traits.iterator.Iterator.rev.trait_default
              (core.iter.traits.iterator.IteratorSliceIter U32)
              (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) i
          let (e1, l) ← fold iter self2 val1
          ok (core.result.Result.Ok l, e1)
        | core.result.Result.Err _ => ok (r1, self2)
      | core.result.Result.Err e1 => ok (core.result.Result.Err e1, self1)) = ok out) :
    ∃ G', EnginePost W G Δ self { out.2 with d := self.d } G' ∧
      (∀ l, out.1 = .Ok l → ∃ τ U, (EngineRd out.2).LvlReads l (us.foldr Lvl.imax U) ∧
        ScopedEvidence W G' o Δ.scope (.infer .full σ e τ) ∧
        Evidence W G'.locals o (.whnf τ (.sort U)) ∧
        (∀ dom body, W.node e = some (.Pi dom body) → τ = .sort U)) ∧
      ∀ f, out.1 = .Err f → FailureIn W G' Δ { out.2 with d := self.d } f := by
  obtain ⟨⟨r, self1⟩, hinf, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hinfOut⟩ := hInfer hinv hrep hσB hei hinf
  cases r with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨G1, hp1.withD_self, (fun l hl => by cases hl), (fun _ hf => by cases hf; receipt)⟩
  | Ok val =>
    obtain ⟨τ, hvalR, hvalSc, hvalUs, hvalEv⟩ := hinfOut
    have hvalEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 e) Δ.scope
        (.infer .full σ e τ) := hvalEv
    obtain ⟨⟨r1, self2⟩, hssl, h⟩ := bind_eq_ok h
    have heA : (evalOrigin W Δ G.handles env1 e).Allows Δ := evalOrigin_allows_of_env hei
    obtain ⟨G2, hp2, hsslOut⟩ := hSSL hp1.inv hvalR (by rw [hp1.sameD]; exact hvalSc _ hσB)
      (hvalUs Δ heA) (EnvAt.post hp1 ⟨σ, hrep, hσB, hei⟩) (infer_out_node (check := true) heA hvalEv) hssl
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨G2, (hp1.trans hp2).withD_self, (fun l hl => by cases hl), (fun _ hf => by cases hf; receipt)⟩
    | Ok val1 =>
      obtain ⟨U, hUR, hwh⟩ := hsslOut
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl
      cases Result.ok_injective hsl
      obtain ⟨it, hit, h⟩ := bind_eq_ok h
      unfold core.slice.Slice.iter at hit
      cases Result.ok_injective hit
      obtain ⟨rit, hrit, h⟩ := bind_eq_ok h
      unfold core.iter.traits.iterator.Iterator.rev.trait_default
        core.iter.traits.iterator.Iterator.rev.default at hrit
      cases Result.ok_injective hrit
      obtain ⟨⟨e1, l⟩, hfd, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hp12 := hp1.trans hp2
      obtain ⟨hp3, hlR⟩ := hfold _ _ _ _ hfd G2 Δ us U hp2.inv rfl
        (hfor.imp (fun _ _ hr => hp12.ext.lvl hr)) hUR
      refine ⟨G2, (hp12.trans hp3).withD_self, fun l' hl' => ?_, fun _ hf => by cases hf⟩
      cases hl'
      refine ⟨τ, U, hlR, ?_, ?_, fun dom body hpi => absurd hpi (hnotPi dom body)⟩
      · exact (scopedEvidence_mono_origin' hoR hvalEv').mono hp2.ghost.locals hp2.ghost.scopes
      · exact evidence_mono_origin' (refines_trans hvalUs hoR) hwh

theorem evalOrigin_post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {σ : CEnv}
    (hp : EnginePost W G Δ en en' G') (hrep : EnvRep (EngineRd en) env1 σ) :
    evalOrigin W Δ G'.handles env1 e = evalOrigin W Δ G.handles env1 e := by
  by_cases hf : HasFree W e
  · rw [evalOrigin_has_free hf, evalOrigin_has_free hf]
  · rw [evalOrigin_no_free hf, evalOrigin_no_free hf, hp.ghost.envOrigin hrep]

theorem allows_refines_dep {o : LocalOrigin} {Δ : Ctx} (h : o.Allows Δ) :
    o.Refines (.dependent Δ.context) := fun _ hΔ' => allows_of_context h hΔ'

/-- The environment's origin refines the origin of any term evaluated in it. -/
theorem env_refines_evalOrigin {W : World} {Δ : Ctx} {H : Handles} {env1 : nbe.EnvId}
    {e : U32} (h : (H.env env1).Allows Δ) : (H.env env1).Refines (evalOrigin W Δ H env1 e) := by
  by_cases hf : HasFree W e
  · rw [evalOrigin_has_free hf]; exact allows_refines_dep h
  · rw [evalOrigin_no_free hf]; exact fun _ h' => h'

/-- The telescope loop of `check_telescope_inner`: a `Pi` node checks its
domain and continues under a fresh variable; any other node is inferred and closes the fold. -/
private theorem tele_inner_loop {W : World}
    (hEval : EvalFnSpec W nbe.Engine.eval) (hInfer : InferSpec W nbe.Engine.infer)
    (hSSL : SourceSortLevelSpec W nbe.Engine.source_sort_level) (saved_d : U32) :
    ∀ (self : nbe.Engine) (e : U32) (env1 : nbe.EnvId)
      (sorts : smallvec.SmallVec (Array U32 8#usize) U32)
      (out : (core.result.Result U32 nbe.Fail) × nbe.Engine),
      nbe.Engine.check_telescope_inner_loop0 self e saved_d env1 sorts = ok out →
      ∀ (G : Ghost) (Δ : Ctx) (σ : CEnv) (o : LocalOrigin) (us : List Lvl),
        Inv W G Δ self → EnvRep (EngineRd self) env1 σ → σ.Below self.d.val →
        (G.handles.env env1).Allows Δ → (evalOrigin W Δ G.handles env1 e).Refines o →
        List.Forall₂ (EngineRd self).LvlReads sorts.data.val us →
        ∃ G', EnginePost W G Δ self { out.2 with d := self.d } G' ∧
          (∀ l, out.1 = .Ok l → ∃ τ U, (EngineRd out.2).LvlReads l (us.foldr Lvl.imax U) ∧
            ScopedEvidence W G' o Δ.scope (.infer .full σ e τ) ∧
            Evidence W G'.locals o (.whnf τ (.sort U)) ∧
            (∀ dom body, W.node e = some (.Pi dom body) → τ = .sort U)) ∧
          ∀ f, out.1 = .Err f → FailureIn W G' Δ { out.2 with d := self.d } f := by
  partial_induct nbe.Engine.check_telescope_inner_loop0
  intro loop ih self e env1 sorts out h G Δ σ o us hinv hrep hσB hei hoR hfor
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  have hpkE : pk = p.kind := (Result.ok_injective hpk).symm
  subst hpkE
  obtain ⟨bk, hbk, h⟩ := bind_eq_ok h
  split at h
  · rename_i hbT
    subst hbT
    have hkne : p.kind ≠ .Pi := packedKind_ne_true_ov hbk
    have hnot : ∀ dom body, W.node e ≠ some (.Pi dom body) := by
      intro dom body hc
      obtain ⟨nd, hW, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hSt⟩ :=
        hinv.world.packed vw e p hvw hp
      rw [hc] at hW
      cases hW
      cases hk : p.kind with
      | Pi => exact hkne hk
      | Bound => cases hB hk
      | Free => cases hF hk
      | «Sort» => cases hS hk
      | App => cases hA hk
      | Lam => cases hL hk
      | Const => obtain ⟨_, hx, _⟩ := hC hk; cases hx
      | Let => obtain ⟨_, _, hx, _⟩ := hLet hk; cases hx
      | Proj => obtain ⟨_, _, hx, _⟩ := hPr hk; cases hx
      | Nat => obtain ⟨_, hx, _⟩ := hN hk; cases hx
      | Str => obtain ⟨_, hx, _⟩ := hSt hk; cases hx
    exact tele_leaf hInfer hSSL tele_fold0_spec hnot hinv hrep hσB hei hoR hfor h
  · rename_i hbF
    have hbF' : bk = false := by simpa using hbF
    subst hbF'
    have hWn0 := packed_pi_node hinv hvw hp (packedKind_ne_false_ov hbk)
    obtain ⟨⟨dom, body⟩, hbin, h⟩ := bind_eq_ok h
    unfold scope_backend.PackedNode.binary at hbin
    obtain ⟨hda, hdb⟩ := Prod.mk.inj (Result.ok_injective hbin)
    have hWn : W.node e = some (.Pi dom body) := by rw [← hda, ← hdb]; exact hWn0
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨fd, ed⟩, hfd, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G, (EnginePost.of_fail_depth_limit hinv hfd).withD_self, (fun l hl => by cases hl),
        (fun _ _ => FailureIn.of_plain (fun f hf => fail_depth_limit_plain hfd f hf))⟩
    · have henvR : (G.handles.env env1).Refines o :=
        refines_trans (env_refines_evalOrigin hei) hoR
      have hdomR : (evalOrigin W Δ G.handles env1 dom).Refines o := by
        by_cases hf : HasFree W dom
        · have hfe : HasFree W e := .piD hWn hf
          rw [evalOrigin_has_free hf]; rw [evalOrigin_has_free hfe] at hoR; exact hoR
        · rw [evalOrigin_no_free hf]; exact henvR
      obtain ⟨⟨r, self1⟩, hinf, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hinfOut⟩ := hInfer hinv hrep hσB hei hinf
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨G1, hp1.withD_self, (fun l hl => by cases hl), (fun _ hf => by cases hf; receipt)⟩
      | Ok val =>
        obtain ⟨dt, hvalR, hvalSc, hvalUs, hvalEv⟩ := hinfOut
        have hvalEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles env1 dom) Δ.scope
            (.infer .full σ dom dt) := hvalEv
        obtain ⟨⟨r1, self2⟩, hssl, h⟩ := bind_eq_ok h
        have hdA : (evalOrigin W Δ G.handles env1 dom).Allows Δ := evalOrigin_allows_of_env hei
        obtain ⟨G2, hp2, hsslOut⟩ := hSSL hp1.inv hvalR (by rw [hp1.sameD]; exact hvalSc _ hσB)
          (hvalUs Δ hdA) (EnvAt.post hp1 ⟨σ, hrep, hσB, hei⟩) (infer_out_node (check := true) hdA hvalEv) hssl
        cases r1 with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨G2, (hp1.trans hp2).withD_self, (fun l hl => by cases hl), (fun _ hf => by cases hf; receipt)⟩
        | Ok val1 =>
          obtain ⟨udom, hudR, hwh⟩ := hsslOut
          obtain ⟨sorts1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨⟨r2, self3⟩, hev, h⟩ := bind_eq_ok h
          have hp12 := hp1.trans hp2
          have hei2 : (G2.handles.env env1).Allows Δ := by rw [hp12.ghost.envOrigin hrep]; exact hei
          obtain ⟨G3, hp3, hevOut⟩ := hEval hp2.inv (hrep.mono hp12.ext)
            (by rw [hp12.sameD]; exact hσB) hei2 hev
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨G3, hp13.withD_self, (fun l hl => by cases hl), (fun _ hf => by cases hf; receipt)⟩
          | Ok val2 =>
            obtain ⟨d, hdR, hdSc, hdUs, hdEv⟩ := hevOut
            obtain ⟨⟨x, self4⟩, hfr, h⟩ := bind_eq_ok h
            obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
            obtain ⟨⟨env2, self5⟩, hext, h⟩ := bind_eq_ok h
            obtain ⟨G4, hp4, hxR, hGx⟩ := Inv.of_fresh hp3.inv hdR hfr
            have hpA := hp13.trans hp4
            have hk : self3.d.val = self.d.val := by rw [hp13.sameD]
            have hi2v : i2.val = self3.d.val + 1 := by
              rw [← Result.ok_injective hi2]
              change (self4.d.wrapping_add 1#u32).val = _
              rw [hp4.sameD]
              exact Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr)
            have hdomR3 : (evalOrigin W Δ G3.handles env1 dom).Refines o := by
              rw [evalOrigin_post hp13 hrep]; exact hdomR
            have hdA3 : (evalOrigin W Δ G3.handles env1 dom).Allows Δ :=
              evalOrigin_allows_of_env (by rw [hp13.ghost.envOrigin hrep]; exact hei)
            have hxA : (G4.handles.val x).Allows Δ := by rw [hGx]; exact hdUs Δ hdA3
            have hei4 : (G4.handles.env env1).Allows Δ := by
              rw [hpA.ghost.envOrigin hrep]; exact hei
            obtain ⟨G5, hp5, hrep5, hGe5⟩ := Inv.of_extend (Inv.withD hp4.inv i2)
              (hrep.mono hpA.ext) hxR hei4 hxA hext
            have hd5 : self5.d = i2 := hp5.sameD
            have hσk : σ.Below self3.d.val := by rw [hk]; exact hσB
            have hdk : d.Below self3.d.val := hdSc _ hσk
            have hxB : (CVal.rigidVar self3.d.val d).Below self5.d.val := by
              rw [hd5, hi2v]
              exact .neutral (.rigid (by omega) (CVal.Below.mono (by omega) hdk))
                (fun _ hm => by cases hm)
            have hσ5 : (σ.push (CVal.rigidVar self3.d.val d)).Below self5.d.val :=
              CEnv.Below.push (CEnv.Below.mono (by rw [hd5, hi2v]; omega) hσk) hxB
            have hei5 : (G5.handles.env env2).Allows Δ :=
              hGe5 Δ (LocalOrigin.join_allows_refines hei4 hxA).1
            have hxR' : (G4.handles.val x).Refines o := by
              rw [hGx]; exact refines_trans hdUs hdomR3
            have henvR4 : (G4.handles.env env1).Refines o := by
              rw [hpA.ghost.envOrigin hrep]; exact henvR
            have hbodyR : (evalOrigin W Δ G5.handles env2 body).Refines o := by
              by_cases hf : HasFree W body
              · have hfe : HasFree W e := .piB hWn hf
                rw [evalOrigin_has_free hf]; rw [evalOrigin_has_free hfe] at hoR; exact hoR
              · rw [evalOrigin_no_free hf]
                exact refines_trans hGe5 (fun Δ' hΔ' =>
                  (LocalOrigin.join_allows_refines (henvR4 Δ' hΔ') (hxR' Δ' hΔ')).1)
            have hsorts1 : sorts1.data.val = sorts.data.val ++ [val1] := by
              unfold smallvec.SmallVec.push at hpush
              obtain ⟨dat, hdat, hpush⟩ := bind_eq_ok hpush
              cases Result.ok_injective hpush
              exact vec_push_val' hdat
            have hx5 : StoreExtends (EngineRd self) (EngineRd self5) := hpA.ext.trans hp5.ext
            have hfor5 : List.Forall₂ (EngineRd self5).LvlReads sorts1.data.val (us ++ [udom]) := by
              rw [hsorts1]
              exact List.rel_append (hfor.imp (fun _ _ hr => hx5.lvl hr))
                (.cons (((hp3.ext.trans hp4.ext).trans hp5.ext).lvl hudR) .nil)
            obtain ⟨G6, hp6, hout, hfail⟩ := ih _ _ _ _ _ h G5 Δ _ o (us ++ [udom]) hp5.inv hrep5 hσ5
              hei5 hbodyR hfor5
            have hfin := EnginePost.trans_withD hpA (hp5.trans hp6)
            rw [engine_withD_withD] at hfin
            refine ⟨G6, hfin, fun l hl => ?_, hfail⟩
            obtain ⟨τb, Ub, hlR, hinfB, hwhB, _⟩ := hout l hl
            have hg16 : LocalTable.Grows G1.locals G6.locals :=
              (grows_of_post hp2).trans' ((grows_of_post hp3).trans' ((grows_of_post hp4).trans'
                ((grows_of_post hp5).trans' (grows_of_post hp6))))
            have hg26 : LocalTable.Grows G2.locals G6.locals :=
              (grows_of_post hp3).trans' ((grows_of_post hp4).trans'
                ((grows_of_post hp5).trans' (grows_of_post hp6)))
            have hg36 : LocalTable.Grows G3.locals G6.locals :=
              (grows_of_post hp4).trans' ((grows_of_post hp5).trans' (grows_of_post hp6))
            refine ⟨.sort (udom.imax Ub), udom.imax Ub, by rw [List.foldr_append] at hlR; exact hlR,
              ScopedEvidence.of_oreplay hp6.inv.frame.scopeEntry (fun Δ' hf => ?_),
              fun _ _ _ => .whnfRefl, fun _ _ _ => rfl⟩
            exact .inferPi hWn
              (ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvalEv' hdomR hg16 Δ' hf)
              (Evidence.oreplay hwh (refines_trans hvalUs hdomR) hg26 Δ' hf)
              (Evidence.oreplay hdEv hdomR3 hg36 Δ' hf) hσk hdk
              (ScopedEvidence.oreplay hp6.inv.frame.scopeEntry hinfB (fun _ h' => h')
                (fun _ _ _ h' => h') Δ' hf)
              (Evidence.oreplay hwhB (fun _ h' => h') (fun _ _ _ h' => h') Δ' hf)

theorem scopedEvidence_to_anyScope' {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {o : LocalOrigin} {σ : CEnv} {e : U32} {τ : CVal}
    (hinv : Inv W G Δ en) (hunsafe : Δ.unsafe_ = false) (hmono : TermMonomorphic W e)
    (h : ScopedEvidence W G o Δ.scope (.infer .full σ e τ)) :
    Evidence W G.locals o (.infer .full σ e τ) := by
  obtain ⟨info, hsc, hd⟩ := h
  have hinfo : info = ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩ :=
    Option.some.inj (hsc.symm.trans hinv.frame.scopeEntry)
  subst hinfo
  intro Δ' hcur hΔ'
  let Δ0 : Ctx :=
    { Δ' with params := Δ.params, scope := Δ.scope, unsafe_ := Δ.unsafe_, partial_ := Δ.partial_ }
  have hd0 : Derives W Δ0 (.infer .full σ e τ) :=
    hd Δ0 hcur rfl rfl rfl rfl (by cases o <;> exact hΔ')
  have hres := Layered.Nbe.scopeIndependentInfer_of_mono
    Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ (show Δ0.unsafe_ = false from hunsafe) hmono hd0
  have hEq : Δ0.rescope Δ'.params Δ'.scope Δ'.unsafe_ Δ'.partial_ = Δ' := by
    cases Δ'; rfl
  rwa [hEq] at hres

theorem take_failure_ok {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.take_failure en = ok (f, en')) :
    en.failure = some f ∧ en' = { en with failure := none } := by
  unfold nbe.Engine.take_failure at h
  revert h
  cases hfo : en.failure with
  | none => intro h; simp [core.option.Option.take, core.option.Option.expect] at h
  | some fo =>
    intro h
    simp [core.option.Option.take, core.option.Option.expect] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- Inference followed by `sort_level` from the root environment, on an engine reached from `en`. -/
private theorem tele_infer_sort {W : World}
    (hInfer : InferSpec W nbe.Engine.infer) (hSL : SortLevelSpec W nbe.Engine.sort_level)
    {G G0 : Ghost} {Δ : Ctx} {en e0 e1 e2 : nbe.Engine} {ty : U32} {val : nbe.V}
    {r2 : core.result.Result U32 nbe.Fail}
    (hinv : Inv W G Δ en) (hp0 : EnginePost W G Δ en e0 G0)
    (hinf : nbe.Engine.infer e0 true nbe.ROOT ty = ok (.Ok val, e1))
    (hsl : nbe.Engine.sort_level e1 val = ok (r2, e2)) :
    ∃ G2, EnginePost W G Δ en e2 G2 ∧
      (∀ l, r2 = .Ok l → ∃ τ u, (EngineRd e2).LvlReads l u ∧
        ScopedEvidence W G2 (evalOrigin W Δ G.handles nbe.ROOT ty) Δ.scope
          (.infer .full CEnv.empty ty τ) ∧
        Evidence W G2.locals (evalOrigin W Δ G.handles nbe.ROOT ty) (.whnf τ (.sort u))) ∧
      (∀ f, r2 = .Err f → FailureIn W G2 Δ e2 f) ∧
      EnginePost W G0 Δ e0 e2 G2 := by
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA0 : (G0.handles.env nbe.ROOT).Allows Δ := by
    rw [hp0.ghost.envOrigin hroot, hinv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, hp1, hout⟩ := hInfer hp0.inv (hroot.mono hp0.ext) CEnv.Below.root hrootA0 hinf
  obtain ⟨τ, hvalR, hvalSc, hvalUs, hvalEv⟩ := hout
  have hoEq : evalOrigin W Δ G0.handles nbe.ROOT ty = evalOrigin W Δ G.handles nbe.ROOT ty :=
    evalOrigin_post hp0 hroot
  rw [hoEq] at hvalUs hvalEv
  have hvalEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles nbe.ROOT ty) Δ.scope
      (.infer .full CEnv.empty ty τ) := hvalEv
  have hoA : (evalOrigin W Δ G.handles nbe.ROOT ty).Allows Δ :=
    evalOrigin_allows_of_env (by rw [hinv.cache.substRootsOrigin.1]; trivial)
  obtain ⟨G2, hp2, hslOut⟩ := hSL hp1.inv hvalR (hvalSc _ CEnv.Below.root) (hvalUs Δ hoA) hsl
  refine ⟨G2, (hp0.trans hp1).trans hp2, fun l hl => ?_, (fun f hf => by subst hf; receipt),
    hp1.trans hp2⟩
  subst hl
  obtain ⟨u, hlR, hwh⟩ := hslOut
  exact ⟨τ, u, hlR, hvalEv'.mono hp2.ghost.locals hp2.ghost.scopes,
    evidence_mono_origin' hvalUs hwh⟩

/-- `Engine::check_telescope`: a successful check of a declared type `ty`
returns a level `l` such that `ty` infers, in the root environment and the engine's checking
scope, a type whose weak head normal form is the sort of `l`. The telescope fast path caches
its result in `s.infer`, keeping the cache invariant. -/
theorem check_telescope_sound (W : World)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.check_telescope en ty = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (∀ l, r = .Ok l → ∃ τ u, (EngineRd en').LvlReads l u ∧
        ScopedEvidence W G' (evalOrigin W Δ G.handles nbe.ROOT ty) Δ.scope
          (.infer .full CEnv.empty ty τ) ∧
        Evidence W G'.locals (evalOrigin W Δ G.handles nbe.ROOT ty) (.whnf τ (.sort u))) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ en' f := by
  have hc := core_fixpoint_contract W
  have hEval : EvalFnSpec W nbe.Engine.eval := engine_eval_sound W
  have hInfer : InferSpec W nbe.Engine.infer := engine_infer_sound W
  have hSL : SortLevelSpec W nbe.Engine.sort_level := engine_sort_level_sound W
  have hSSL : SourceSortLevelSpec W nbe.Engine.source_sort_level :=
    Proof.Core.source_sort_level.eq_functions ▸ hc.source_sort_level
  have hroot : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootI : G.handles.env nbe.ROOT = .independent := hinv.cache.substRootsOrigin.1
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hrootI]; trivial
  unfold nbe.Engine.check_telescope at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  have hpkE : pk = p.kind := (Result.ok_injective hpk).symm
  subst hpkE
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨bpi, hbpi, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl _ =>
    dsimp only at h
    obtain ⟨⟨r1, e1⟩, hinf, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      cases Result.ok_injective h
      obtain ⟨G1, hp1, hinf0⟩ := hInfer hinv hroot CEnv.Below.root hrootA hinf
      exact ⟨G1, hp1, (fun l hl => by cases hl), (fun _ hf => by cases hf; exact hinf0)⟩
    | Ok val =>
      obtain ⟨G2, hp2, hok2, herr2, -⟩ := tele_infer_sort hInfer hSL hinv (EnginePost.refl hinv) hinf h
      exact ⟨G2, hp2, hok2, herr2⟩
  | inr q =>
    dsimp only at h
    cases Result.ok_injective h
    split at hs
    · cases Result.ok_injective hs
    rename_i hbF
    have hbF' : bpi = false := by simpa using hbF
    subst hbF'
    have hWn0 := packed_pi_node hinv hvw hp (packedKind_ne_false_ov hbpi)
    obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
    split at hs
    · cases Result.ok_injective hs
    rename_i hb1F
    have hb1F' : b1 = false := by simpa using hb1F
    subst hb1F'
    have hnf : ¬ HasFree W ty :=
      hinv.world.packedHasFreeFalse vw ty p hvw hp (packed_meta_has_free_ov hm hb1)
    have hoI : evalOrigin W Δ G.handles nbe.ROOT ty = .independent := by
      rw [evalOrigin_no_free hnf, hrootI]
    obtain ⟨scope, hscope, hs⟩ := bind_eq_ok hs
    have hscopeSpec : (scope = nbe.ANY_SCOPE ∧ Δ.unsafe_ = false ∧ TermMonomorphic W ty) ∨
        scope = en.scope := by
      cases hu : en.unsafe_ with
      | true =>
        simp only [hu, ↓reduceIte] at hscope
        exact .inr (Result.ok_injective hscope).symm
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hscope
        obtain ⟨sb, _, hscope⟩ := bind_eq_ok hscope
        split at hscope
        · obtain ⟨b2, hb2, hscope⟩ := bind_eq_ok hscope
          cases b2 with
          | true =>
            simp only [↓reduceIte] at hscope
            exact .inr (Result.ok_injective hscope).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hscope
            exact .inl ⟨(Result.ok_injective hscope).symm, hinv.frame.unsafe_.symm.trans hu,
              hinv.world.packedPolymorphic vw ty p hvw hp (packed_meta_polymorphic_ov hm hb2) hnf⟩
        · exact .inr (Result.ok_injective hscope).symm
    have hscNe0 : scope ≠ 0#u32 := by
      rcases hscopeSpec with ⟨rfl, _, _⟩ | rfl
      · unfold nbe.ANY_SCOPE; decide
      · exact hinv.frame.scopeNeZero
    have hscVal : scope ≠ nbe.ANY_SCOPE → scope.val = Δ.scope := by
      intro hne
      rcases hscopeSpec with ⟨rfl, _, _⟩ | rfl
      · exact absurd rfl hne
      · exact hinv.frame.scope
    have hrootLt : nbe.ROOT.val < U32.max := by
      have hr0 : nbe.ROOT.val = 0 := by unfold nbe.ROOT; rfl
      have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [hr0, hm]; omega
    dsimp only at hs
    obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
    obtain ⟨og, hog, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inr q' =>
      cases Result.ok_injective hs
      cases og with
      | none => cases Result.ok_injective hs1
      | some tp =>
        obtain ⟨t, s2⟩ := tp
        have hs1' : (if s2 = scope then (do
            let (r, self1) ← nbe.Engine.sort_level en t
            ok (Sum.inr (r, self1))) else ok (Sum.inl ())) = ok (Sum.inr (r, en')) := hs1
        by_cases hs2 : s2 = scope
        · subst s2
          simp only [↓reduceIte] at hs1'
          obtain ⟨⟨r0, e1⟩, hsl, hs1'⟩ := bind_eq_ok hs1'
          cases Result.ok_injective hs1'
          have hhas := table_get_has (pack_ne_empty hi1 hrootLt) hog
          obtain ⟨env0, e0, σ0, τ, hk, hrep0, htR, hscT, huT, hInfEv⟩ :=
            hinv.cache.infer i1 (t, scope) hhas
          obtain ⟨henvEq, heEq⟩ := pack_inj (hk.symm.trans (pack_val hi1))
          subst env0; subst e0
          have hσ0 : σ0 = CEnv.empty := Reads.functional hrep0 hroot
          subst hσ0
          rw [hrootI] at huT hInfEv
          obtain ⟨G2, hp2, hslOut⟩ := hSL hinv htR (hscT _ CEnv.Below.root) (huT Δ trivial) hsl
          refine ⟨G2, hp2, fun l hl => ?_, fun f hf => by subst hf; exact hslOut⟩
          subst hl
          obtain ⟨u, hlR, hwh⟩ := hslOut
          refine ⟨τ, u, hlR, ?_, evidence_mono_origin' (refines_trans huT
            (fun _ _ => trivial)) hwh⟩
          have hsev : ScopedEvidence W G .independent Δ.scope (.infer .full CEnv.empty ty τ) := by
            by_cases hany : scope = nbe.ANY_SCOPE
            · have hev := hInfEv.2.1 (by rw [hany]; rfl)
              exact ⟨_, hinv.frame.scopeEntry, fun Δ' hcur _ _ _ _ _ => hev Δ' hcur trivial⟩
            · have hev := hInfEv.2.2 (fun h0 => hscNe0 (UScalar.eq_of_val_eq h0))
                (fun ha => hany (UScalar.eq_of_val_eq ha))
              rw [hscVal hany] at hev
              exact hev
          rw [hoI]
          exact hsev.mono hp2.ghost.locals hp2.ghost.scopes
        · simp only [hs2, ↓reduceIte] at hs1'
          cases Result.ok_injective hs1'
    | inl _ =>
      dsimp only at hs
      obtain ⟨⟨res, self1⟩, hinner, hs⟩ := bind_eq_ok hs
      unfold nbe.Engine.check_telescope_inner at hinner
      obtain ⟨sorts, hsorts, hinner⟩ := bind_eq_ok hinner
      unfold smallvec.SmallVec.new at hsorts
      cases Result.ok_injective hsorts
      obtain ⟨G1, hp1, hout, hfail⟩ := tele_inner_loop hEval hInfer hSSL en.d _ _ _ _ _ hinner G Δ
        CEnv.empty (evalOrigin W Δ G.handles nbe.ROOT ty) [] hinv hroot CEnv.Below.root hrootA
        (fun _ h' => h') .nil
      cases res with
      | Ok l =>
        obtain ⟨⟨sortV, self2⟩, hsort, hs⟩ := bind_eq_ok hs
        obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
        obtain ⟨t', ht', hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨τ, U, hlR, hinfE, hwhE, hpiT⟩ := hout l rfl
        have hτ : τ = .sort U := hpiT p.a p.b hWn0
        subst hτ
        obtain ⟨G2, hp2, hsR, hGs⟩ := Inv.of_sort hp1.inv hlR hsort
        have hinfE2 : ScopedEvidence W G2 .independent Δ.scope
            (.infer .full CEnv.empty ty (.sort U)) := by
          rw [← hoI]; exact hinfE.mono hp2.ghost.locals hp2.ghost.scopes
        have hroot2 : G2.handles.env nbe.ROOT = .independent := hp2.inv.cache.substRootsOrigin.1
        have hInfEv : InferEvidence W G2 (G2.handles.env nbe.ROOT) scope.val CEnv.empty ty
            (.sort U) := by
          rw [hroot2]
          refine ⟨fun h0 => absurd (UScalar.eq_of_val_eq h0) hscNe0, fun ha => ?_,
            fun _ ha => ?_⟩
          · rcases hscopeSpec with ⟨_, hunsafe, hmono⟩ | rfl
            · exact scopedEvidence_to_anyScope' hp2.inv hunsafe hmono hinfE2
            · exact absurd (UScalar.eq_of_val_eq ha) hinv.frame.scopeNeAny
          · have hne : scope ≠ nbe.ANY_SCOPE := fun hc => ha (by rw [hc]; rfl)
            rw [hscVal hne]; exact hinfE2
        have hp3 := hp2.inv.setInfer ht' (pack_val hi3)
          (hroot.mono (hp1.ext.trans hp2.ext)) hsR (fun _ _ => .sort)
          (by rw [hGs]; exact fun _ _ => trivial) hInfEv
        refine ⟨G2, hp1.trans (hp2.trans hp3), fun l' hl' => ?_, fun _ hf => by cases hf⟩
        cases hl'
        refine ⟨.sort U, U, (hp2.ext.trans hp3.ext).lvl hlR, ?_, fun _ _ _ => .whnfRefl⟩
        rw [hoI]; exact hinfE2
      | Err f =>
        -- The telescope walk failed: take its recorded failure, and keep it unless the plain
        -- inference path below succeeds.
        obtain ⟨⟨err, self2⟩, htf, hs⟩ := bind_eq_ok hs
        obtain ⟨hfo, rfl⟩ := take_failure_ok htf
        have hfeOK : FailureOK G1 Δ (EngineRd { self1 with d := en.d }) (fun e => (W.node e).isSome) err :=
          hfail f rfl err hfo
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        have hpT : EnginePost W G1 Δ { self1 with d := en.d }
            { { self1 with d := en.d } with failure := none } G1 := EnginePost.of_failure hp1.inv
        have hp1T := hp1.trans hpT
        rcases err with (e | e) | dg
        all_goals
          simp only at hs
          simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hs
        all_goals first
          | (cases Result.ok_injective hs
             -- An unsupported-feature failure is final.
             exact ⟨G1, hp1T.trans (EnginePost.of_failure hpT.inv), (fun l hl => by cases hl),
               fun _ _ fo hfo => by cases hfo; exact hfeOK⟩)
          | (obtain ⟨⟨rr, self3⟩, hinf, hs⟩ := bind_eq_ok hs
             cases rr with
             | Err _ =>
               cases Result.ok_injective hs
               have hrootA1 : (G1.handles.env nbe.ROOT).Allows Δ := by
                 rw [hp1T.ghost.envOrigin hroot]; exact hrootA
               obtain ⟨G2, hp2, hinf0⟩ := hInfer hpT.inv (hroot.mono hp1T.ext) CEnv.Below.root hrootA1 hinf
               exact ⟨G2, hp1T.trans hp2, (fun l hl => by cases hl), (fun _ hf => by cases hf; exact hinf0)⟩
             | Ok val =>
               obtain ⟨⟨r1, self4⟩, hsl, hs⟩ := bind_eq_ok hs
               obtain ⟨G3, hp3, hout3, herr3, hp03⟩ := tele_infer_sort hInfer hSL hinv hp1T hinf hsl
               cases r1 with
               | Ok l1 =>
                 cases Result.ok_injective hs
                 exact ⟨G3, hp3, fun l hl => hout3 l hl, fun e he => herr3 e he⟩
               | Err _ =>
                 cases Result.ok_injective hs
                 refine ⟨G3, hp3.trans (EnginePost.of_failure hp3.inv), (fun l hl => by cases hl),
                   fun _ _ fo hfo => ?_⟩
                 cases hfo
                 exact FailureOK.mono (hpT.ext.trans hp03.ext) (hpT.ghost.trans hp03.ghost hpT.ext)
                   (fun _ he => he) hfeOK)


end Layered.Nbe.Physical

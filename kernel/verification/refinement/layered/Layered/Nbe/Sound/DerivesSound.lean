import Layered.Nbe.Sound.BasicRules
import Layered.Nbe.Sound.BuiltinAndConvRules
import Layered.Nbe.Sound.RescopedAndCheckRules
import Layered.Nbe.Sound.BinderAndFullRules
import Layered.Nbe.Sound.SpinesAndCheckRules
import Layered.Nbe.Sound.ProjectionAndEtaRules
import Layered.Nbe.Sound.EvalAndDomRules
import Layered.Nbe.Sound.InferAndVTypeRules
import Layered.Nbe.Sound.ConvAndCongRules
import Layered.Nbe.Sound.StringNativeRules
import Layered.Nbe.Sound.ProjTypeRules
import Layered.Nbe.Sound.IotaAndQuotRules

/-!
# Route L Logical-Half Closure: `Derives → SoundnessMotive`

Simultaneous structural induction over all 177 constructors of `Derives`, closing the logical half
of Route L (`Derives W Δ f → SoundnessMotive W g Δ f`) under `GenKnownMatch W g`.
-/

set_option autoImplicit false

namespace Layered.Nbe.Sound

/-- **Logical-half headline theorem:** every derivation `Derives W Δ f` across all 177 rules
satisfies `SoundnessMotive W g Δ f` for any generator context `g` matching `W.known`. -/
theorem derives_sound {W : World} {g : GenContextC} {Δ : Ctx} {f : Form}
    (hkm : GenKnownMatch W g) (hd : Derives W Δ f) : SoundnessMotive W g Δ f := by
  induction hd with
  | bound h1 h2 => exact sound_bound h1 h2
  | free h1 h2 h3 => exact sound_free h1 h2 h3
  | sort h1 h2 h3 => exact sound_sort h1 h2 h3
  | const h1 h2 _ h4 => exact sound_const h1 h2 h4
  | nat h1 => exact sound_nat h1
  | str h1 => exact sound_str h1
  | lam h1 h2 h3 => exact sound_lam h1 h2 h3
  | pi h1 h2 h3 => exact sound_pi h1 h2 h3
  | app h1 _ _ _ ih1 ih2 ih3 => exact sound_app h1 ih1 ih2 ih3
  | letE h1 _ _ ih1 ih2 => exact sound_letE h1 ih1 ih2
  | proj h1 _ _ ih1 ih2 => exact sound_proj h1 ih1 ih2
  | beta _ ih => exact sound_beta ih
  | stuckApp _ => exact sound_stuckApp
  | neutralApp _ => exact sound_neutralApp
  | applySpineNil => exact sound_applySpineNil
  | applySpineCons _ _ ih1 ih2 => exact sound_applySpineCons ih1 ih2
  | ctorProjNever h1 h2 h3 h4 _ => exact sound_ctorProj h1 h2 h3 h4
  | ctorProjChecked h1 h2 h3 h4 _ _ _ _ => exact sound_ctorProj h1 h2 h3 h4
  | neutralProj _ => exact sound_neutralProj
  | strProj _ _ _ ih1 ih2 ih3 => exact sound_strProj ih1 ih2 ih3
  | strNil h1 h2 _ _ _ h6 h7 d1 _ _ ih2 =>
    exact sound_strNil hkm h1 h2 h6 h7 d1 ih2
  | strCons d1 h2 h3 h4 h5 h6 h7 d2 d3 d4 d5 _ ih1 _ _ _ _ ih6 =>
    exact sound_strCons hkm d1 ih1 h2 h3 h4 h5 h6 h7 d2 d3 d4 d5 ih6
  | strCtor h1 _ h3 h4 _ ih1 ih2 => exact sound_strCtor hkm h1 ih1 h3 h4 ih2
  | @stringIO Δ _ _ _ h1 h2 h3 =>
    have hf := sound_stringFullSchema (Δ := Δ) hkm h1 h2 h3
    exact ⟨hf.1, hf.2.1, fun h => nomatch h⟩
  | stringFullSchema h1 h2 h3 => exact sound_stringFullSchema hkm h1 h2 h3
  | asNatLit _ ih => exact sound_asNatLit ih
  | asNatZero _ h2 ih => exact sound_asNatZero ih h2
  | asNatSucc _ h2 _ ih1 ih2 => exact sound_asNatSucc ih1 h2 ih2
  | whnfRefl => exact sound_whnfRefl
  | whnfStep _ _ ih1 ih2 => exact sound_whnfStep ih1 ih2
  | stepLocal _ _ h3 ih1 ih2 => exact sound_stepLocal ih1 ih2 h3
  | stepLet _ ih1 => exact sound_stepLet ih1
  | stepProj _ _ _ ih1 ih2 ih3 => exact sound_stepProj ih1 ih2 ih3
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 => exact sound_stepNative hkm h1 h2 h3 ih1 ih2 h6
  | stepSucc h1 _ _ _ _ _ ih1 => exact sound_stepSucc h1 ih1
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 => exact sound_stepDelta h1 h2 h3 h4 h5 ih1 ih2
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 _ ih6 ih7 => exact sound_stepIota h1 h2 h3 h4 ih1 ih2 ih3 ih4 h9 h10 h11 h12 h13 h15 ih6 ih7
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 _ ih3 ih4 =>
    exact sound_stepQuot h1 h2 h3 ih1 h6 ih3 ih4 h9
  | iotaPlain => exact sound_iotaPlain
  | iotaKLike _ ih => exact sound_iotaKLike ih
  | etaSame => exact sound_etaSame
  | etaExpand _ _ ih =>
    exact sound_etaExpand ih
  | litSame => exact sound_litSame
  | litNat h1 => exact sound_litNat hkm h1
  | litStr _ _ ih1 ih2 => exact sound_litStr ih1 ih2
  | checkK => exact sound_checkK
  | checkPositive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact sound_checkPositive
  | checkFamily _ _ _ _ _ _ _ _ _ _ =>
    exact sound_checkFamily
  | quotPositive _ _ _ _ _ =>
    exact sound_quotPositive
  | quotFamily _ _ _ _ _ _ =>
    exact sound_quotFamily
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 => exact sound_kCtor ih1 ih2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih5 ih6
  | structEta h1 _ _ _ _ h6 h7 _ h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_structEta h1 ih1 ih2 ih3 h6 h7 h9 h10 h11 h12 h13 ih4 ih5
  | etaNotProp _ ih => exact sound_etaNotProp ih
  | etaProofOnly _ _ ih1 ih2 => exact sound_etaProofOnly ih1 ih2
  | etaFieldsDone => exact sound_etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => exact sound_etaFieldsNext h1 ih1 ih2 ih3
  | proofOnly h1 h2 h3 h4 d1 d2 _ ih1 ih2 ih3 =>
    exact sound_proofOnly h1 h2 h3 h4 d1 ih1 d2 ih2 ih3
  | fieldsEnd d1 _ _ =>
    exact sound_fieldsEnd d1
  | fieldsStep d1 h2 _ _ h5 h6 d4 _ ih1 ih2 ih3 ih4 ih5 =>
    exact sound_fieldsStep d1 ih1 h2 ih2 ih3 h5 h6 d4 ih4 ih5
  | instManyNil => exact sound_instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 => exact sound_instManyCons ih1 h2 ih2 ih3
  | majorPremise _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact sound_majorPremise ih1 ih2 ih3 ih4
  | sameFamily _ _ _ _ _ _ _ =>
    exact sound_sameFamily
  | convArgsNil => exact sound_convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 => exact sound_convArgsCons ih1 ih2 ih3
  | convRefl => exact sound_convRefl
  | convCong _ ih => exact sound_convCong ih
  | convStepL _ _ _ ih1 ih2 ih3 => exact sound_convStepL ih1 ih2 ih3
  | convStepR _ _ _ ih1 ih2 ih3 => exact sound_convStepR ih1 ih2 ih3
  | convWhnfL _ _ _ ih1 ih2 ih3 => exact sound_convWhnfL ih1 ih2 ih3
  | convWhnfR _ _ _ ih1 ih2 ih3 => exact sound_convWhnfR ih1 ih2 ih3
  | convLam _ _ _ _ h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih8 ih9 => exact sound_convLam ih1 ih2 ih3 ih4 h5 h6 h7 ih5 ih6 ih8 ih9
  | convPi h1 h2 _ _ _ _ h7 h8 h9 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact sound_convPi h1 h2 ih1 ih2 ih3 ih4 h7 h8 h9 ih5 ih6 ih7 ih8
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact sound_convPiUnused h1 h2 h3 h4 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | convNeutral h1 _ ih => exact sound_convNeutral h1 ih
  | convProj _ _ _ ih1 ih2 ih3 => exact sound_convProj ih1 ih2 ih3
  | convStuck _ _ _ ih1 ih2 ih3 => exact sound_convStuck ih1 ih2 ih3
  | convStrEq h1 h2 => exact sound_convStrEq h1 h2
  | convNatZero h1 h2 => exact sound_convNatZero h1 h2
  | convNatPred h1 h2 _ _ ih1 ih2 => exact sound_convNatPred h1 h2 ih1 ih2
  | convProof _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_convProof ih1 ih2 ih3 ih4 ih5
  | convEta _ _ h3 _ _ _ _ h8 h9 _ h11 _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 => exact sound_convEta ih1 ih2 h3 ih3 ih4 ih5 ih6 h8 h9 h11 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14
  | convEtaR _ _ h3 _ _ _ _ h8 h9 _ h11 _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 => exact sound_convEtaR ih1 ih2 h3 ih3 ih4 ih5 ih6 h8 h9 h11 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14
  | convNatL h1 _ ih => exact sound_convNatL h1 ih
  | convNatR h1 _ ih => exact sound_convNatR h1 ih
  | convStrL _ _ _ ih1 ih2 ih3 => exact sound_convStrL ih1 ih2 ih3
  | convStrR _ _ _ ih1 ih2 ih3 => exact sound_convStrR ih1 ih2 ih3
  | convStructEta _ ih => exact sound_convStructEta ih
  | convStructEtaR _ ih => exact sound_convStructEtaR ih
  | convUnit _ _ _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_convUnit ih1 ih2 h5 h6 h7 h8 h9 h10 h11 ih3 ih4 ih5
  | etaConv _ h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_etaConv h2 h3 h4 h5 ih1 ih2 ih3 ih4 ih5
  | etaConvFieldsNil => exact sound_etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 => exact sound_etaConvFieldsCons ih1 ih2 ih3 ih4
  | etaConvPartial _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_etaConvPartial ih1 ih2 ih3 ih4 ih5
  | etaConvUnderStep _ h2 _ h4 h5 _ h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact sound_etaConvUnderStep ih1 h2 ih2 h4 h5 h7 h8 ih3 ih4 ih5 ih6
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 => exact sound_etaConvUnderDone h1 h2 h3 h4 ih1
  | spinesNil => exact sound_spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 => exact sound_spinesApp ih1 ih2 ih3
  | spinesProof _ _ _ ih1 ih2 => exact sound_spinesProof ih1 ih2
  | spinesAbsent _ _ h3 ih => exact sound_spinesAbsent ih h3
  | sigArg h1 _ _ ih1 ih2 => exact sound_sigArg h1 ih1 ih2
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 => exact sound_teleHere ih1 h2 ih2 ih3 h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 => exact sound_teleNext h1 ih1 h3 ih2 h5 h6 ih3 ih4
  | congRefl => exact sound_congRefl
  | congClosure h1 => exact sound_congClosure h1
  | congConv _ _ ih1 ih2 => exact sound_congConv ih1 ih2
  | congOfBody _ ih => exact sound_congOfBody ih
  | congNeutral h1 _ ih => exact sound_congNeutral h1 ih
  | congPi _ _ _ _ h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact sound_congPi ih1 ih2 ih3 ih4 h5 h6 h7 ih5 ih6 ih7 ih8
  | congArgsNil => exact sound_congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => exact sound_congArgsCons ih1 ih2 ih3
  | congBodyRefl => exact sound_congBodyRefl
  | congBodyClosure h1 => exact sound_congBodyClosure h1
  | congBodyNeutral h1 _ ih => exact sound_congBodyNeutral h1 ih
  | congBodyProj _ _ _ ih1 ih2 ih3 => exact sound_congBodyProj ih1 ih2 ih3
  | congBodyLam _ _ _ _ h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact sound_congBodyLam ih1 ih2 ih3 ih4 h5 h6 h7 ih5 ih6 ih7 ih8
  | congBodyPi _ ih => exact sound_congBodyPi ih
  | domLam _ ih => exact sound_domLam ih
  | domPi _ ih => exact sound_domPi ih
  | domLamType => exact sound_domLamType
  | constType h1 h2 h3 _ ih => exact sound_constType h1 h2 h3 ih
  | headRigid => exact sound_headRigid
  | headLoc => exact sound_headLoc
  | headConst h1 h2 h3 _ ih => exact sound_headConst h1 h2 h3 ih
  | headProj _ _ ih1 ih2 => exact sound_headProj ih1 ih2
  | headStuck _ ih1 => exact sound_headStuck ih1
  | headLet => exact sound_headLet
  | inferBound h1 h2 _ ih => exact sound_inferBound h1 h2 ih
  | inferFree h1 h2 h3 =>
    exact sound_inferFree h1 h2 h3
  | @inferSort _ gr _ _ _ _ h1 h2 h3 =>
    cases gr with
    | io => exact sound_inferSort_io h1 h2
    | full => exact sound_inferSort_full h1 h2 (h3 rfl)
  | @inferConst _ gr _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih =>
    cases gr with
    | io => exact sound_inferConst_io h1 h2 ih
    | full => exact sound_inferConst_full h1 h2 h3 h4 (h5 rfl) ih
  | inferNat h1 h2 h3 => exact sound_inferNat hkm h1 h2 h3
  | inferStr h1 _ ih => exact sound_inferStr h1 ih
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 => exact sound_appIOUses h1 ih1 ih2 h4 ih3 ih4
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 => exact sound_appIOAvoids h1 ih1 ih2 h4 h5 ih3
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact sound_appFullUses h1 ih1 ih2 h4 ih3 ih4 ih5 ih6 ih7 ih8
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 => exact sound_appFullAvoids h1 ih1 ih2 h4 ih3 ih4 ih5 ih6 h9 ih7
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 => exact sound_appFullLamClosed h1 h2 ih1 ih2 ih3 h6 h7 ih4 ih5 ih6 ih7 h12
  | inferAgree h1 h2 _ ih => exact sound_inferAgree h1 h2 ih
  | lamIO h1 _ h3 h4 ih => exact sound_lamIO h1 ih h3 h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 => exact sound_lamFull h1 ih1 ih2 ih3 h5 h6 ih4 h8 h9
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_inferPi h1 ih1 ih2 ih3 h5 h6 ih4 ih5
  | letIO h1 _ _ ih1 ih2 => exact sound_letIO h1 ih1 ih2
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 => exact sound_letFull h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | inferProj h1 _ _ _ ih1 ih2 ih3 => exact sound_inferProj h1 ih1 ih2 ih3
  | ioOfFull _ ih => exact sound_ioOfFull ih
  | vSortIO => exact sound_vSortIO
  | vSortFull _ => exact sound_vSortFull
  | vNat h1 h2 => exact sound_vNat hkm h1 h2
  | vStr _ ih => exact sound_vStr ih
  | vLamIO _ ih => exact sound_vLamIO ih
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 => exact sound_vLamFull ih1 ih2 ih3 h4 h5 ih4
  | vPiIO h1 _ ih => exact sound_vPiIO h1 ih
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_vPiFull ih1 ih2 ih3 h4 h5 ih4 ih5
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_vLamTypeFull ih1 ih2 h3 h4 ih3 ih4 ih5
  | vNeutral _ _ ih1 ih2 => exact sound_vNeutral ih1 ih2
  | vtypeVariant h1 _ ih => exact sound_vtypeVariant h1 ih
  | vtypeIOOfFull _ ih => exact sound_vtypeIOOfFull ih
  | spineNil => exact sound_spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 => exact sound_spineAppIO ih1 h2 ih2 ih3
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 => exact sound_spineAppFull ih1 h2 ih2 ih3 ih4 ih5 ih6 ih7
  | instPi _ ih => exact sound_instPi ih
  | instLamType _ ih => exact sound_instLamType ih
  | levelSort _ ih => exact sound_levelSort ih
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 => exact sound_levelPi ih1 h2 ih2 ih3 h5 h6 ih4 ih5
  | levelNeutral _ _ _ ih1 ih2 ih3 => exact sound_levelNeutral ih1 ih2 ih3
  | propSort _ ih => exact sound_propSort ih
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 => exact sound_propPi ih1 h2 ih2 h4 h5 ih3 ih4
  | propYes _ _ _ h4 ih1 ih2 ih3 => exact sound_propYes ih1 ih2 ih3 h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => exact sound_propNo ih1 ih2 ih3 h4
  | propGuardSkip => exact sound_propGuardSkip
  | propGuardCheck _ ih => exact sound_propGuardCheck ih
  | projPropIO => exact sound_projPropIO
  | projPropDeclared _ => exact sound_projPropDeclared
  | projPropCheck _ _ ih => exact sound_projPropCheck ih
  | projType _ h2 _ h3 h4 h5 _ d3 d4 d5 d6 h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact sound_projType ih1 h2 h3 h4 h5 ih2 d3 ih3 d4 ih4 d5 ih5 d6 ih6 h11 ih7 ih8
  | projFieldsDone => exact sound_projFieldsDone
  | projFieldsUses h1 d1 h3 _ _ _ d5 _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact sound_projFieldsUses h1 d1 ih1 h3 ih2 ih3 ih4 d5 ih5 ih6
  | projFieldsAvoids h1 d1 h3 h4 d2 _ ih1 ih2 ih3 =>
    exact sound_projFieldsAvoids h1 d1 ih1 h3 h4 d2 ih2 ih3
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 => exact sound_checkValueBase ih1 ih2 ih3 ih4
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 => exact sound_checkValueLamSame h1 h2 ih1 h4 h5 ih2
  | checkValueLamDiff h1 h2 _ _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 => exact sound_checkValueLamDiff h1 h2 ih1 ih2 ih3 ih4 ih5 ih6 h10 h11 ih7


end Layered.Nbe.Sound

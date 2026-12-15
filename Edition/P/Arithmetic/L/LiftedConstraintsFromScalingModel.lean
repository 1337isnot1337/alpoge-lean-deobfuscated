/- Reading edition
Combines the scaling model, structural laws, and auxiliary parameter estimates to
establish lifted constraints using dimension bounds and the stage scale 100m³.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.L.LiftedRuleRealizationCriteria
import P.Arithmetic.D.DegreeEstimateConstant2000
import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.CoordinateModels.E.EventualSpreadLevelWitnesses

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem combine_scaling_components (hChainIndex : layeredChainIndexLaws) (ref : boundedProductExpansionExistence) (good : ExistsGrowthPrimeAvoidingDivisor) (localShiftPoint : ForwardChainAndDisplacementOfGrowth) (top : LocalValueUpperBoundOfGrowth)
    (auxiliary_structure_of_components : expansionWeightedLowerBound) (small : smallShearDisplacementExistence) (upperRay : towerPointComparisonBounds) (shearMatrix : towerPointShearDisplacementBound) (exists_uniform_gram_eq : exponentBoundsAndShearRenamings) :
    primeFrameExistenceAvoidingDivisors := by
  intro A d n ι _ _ K dep τ hK sh hShiftSpec M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, hm, clean⟩ := good K dep τ hK sh R hShiftSpec M hc hM hM'
  obtain ⟨hEntrywise, mv, hMvSpec, off⟩ := exists_uniform_gram_eq K dep τ hK.num sh R q m hq
  have r := hChainIndex K dep τ hK.num sh
  have hTrueAddLeFalse : ∀ β, (budget K dep ∘ base_proof K dep τ) (β, true) + K.hXAux ≤ (budget K dep ∘ base_proof K dep τ) (β, false) := fun β => by
    have e := r.budgetChainIndex β _ (r.mem_ker_of_span (G.SignedDigitExpansion.slot β)).2.1
    have hIndexJ : 0 ≤ K.J := le_trans (by positivity) hK.num.powerBound3
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L := by unfold ValueContext.L; positivity
    change K.hXAux + K.hXAux ≤ budget K dep (chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β)))
    linarith [hK.num.xs2.2.2.2.1]
  refine ⟨⟨q, R.point2 q m, R.F, budget K dep ∘ base_proof K dep τ, fun l => m * slotExponent K τ l, mv, hq.mem,
    ((A.pl q).center_properties _ 0).2.1, R.geodesicProfile, fun α => r.size _, hTrueAddLeFalse, hEntrywise, hMvSpec, fun z hz => (off z hz).2,
    (localShiftPoint K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, auxiliary_structure_of_components K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, hm, fun ω hω hτ => ⟨R.towerSpan q m ω, ((A.pl q).center_properties _ 0).2.1,
    upperRay K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shearMatrix K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem stage_constraints_of_preliminaries (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (st : AuxiliaryParameterEstimates) {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {S : FrobeniusData d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : CoordinateModels.InfiniteDepthScaling} (pre : FrameReduction S b C J t (100 * m ^ 3)) (hyp : LiftedConstraints.satisfiesStageHypotheses T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : LiftedConstraints.liftedModelPrimeRealization T s m Q' J := by
  have stepOne : FrameReductionEstimates := st.stepOne infinite_depth_scaling_laws
  have stepTwo : frameNumericalBounds := st.stepTwo infinite_depth_scaling_laws stepOne
  have stepThree : frameBoundedRepresentationExistence := st.stepThree infinite_depth_scaling_laws stepOne stepTwo
  have stepFour : framePrimePowerTransvectionControl := st.stepFour infinite_depth_scaling_laws stepOne stepTwo
  have stepFive : frameShiftedTransvectionBound := st.stepFive infinite_depth_scaling_laws stepOne stepTwo
  have bounded_filtration_laws : UniversalFiltrationBounds := st.bounded_filtration_laws infinite_depth_scaling_laws
  have firstConsequence : UniversalLocalFactorNetworkLaws := st.firstConsequence infinite_depth_scaling_laws bounded_filtration_laws
  have auxiliaryInput : gradedFamilyOfGeodesicProfile := st.auxiliaryInput infinite_depth_scaling_laws
  have secondConsequence : representationMetricEstimates := st.secondConsequence infinite_depth_scaling_laws bounded_filtration_laws
  have sideInput : coordinateShearRenamingExistence := st.sideInput infinite_depth_scaling_laws
  have stepInput : coordinateShearInvariance := st.stepInput infinite_depth_scaling_laws
  have stepConsequence : pairedWeightShearInvariance := st.stepConsequence infinite_depth_scaling_laws stepInput
  have extraInput : singleStepContractionLaws := st.extraInput infinite_depth_scaling_laws
  have combinedConsequence : IntegralRepresentation := st.combinedConsequence infinite_depth_scaling_laws firstConsequence auxiliaryInput secondConsequence
  have upperBound : upperLengthBound := st.upperBound infinite_depth_scaling_laws
  have towerBound5 : localLiouvilleInequality := st.towerBound5 infinite_depth_scaling_laws
  have initialInput : layeredChainIndexLaws := st.initialInput infinite_depth_scaling_laws
  have initialAux : layeredChainShearLaws := st.initialAux infinite_depth_scaling_laws initialInput
  have hInitialConsequence : layeredWeightEstimates := st.hInitialConsequence infinite_depth_scaling_laws initialInput
  have initialStep : supportedWeightExtensionBound := st.initialStep infinite_depth_scaling_laws initialInput hInitialConsequence
  have initialFirstConsequence : boundedProductExpansionExistence := st.initialFirstConsequence infinite_depth_scaling_laws initialInput firstConsequence
  have uniform_integral_group_laws : ExistsGrowthPrimeAvoidingDivisor := st.uniform_integral_group_laws infinite_depth_scaling_laws initialInput bounded_filtration_laws combinedConsequence
  have initialExtraConsequence : LayeredContractionConclusion := st.initialExtraConsequence infinite_depth_scaling_laws initialInput extraInput
  have hLocalShift : ForwardChainAndDisplacementOfGrowth := st.hLocalShift infinite_depth_scaling_laws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence extraInput initialExtraConsequence
  have stage_reduction : RenamedShearBound := st.stage_reduction infinite_depth_scaling_laws initialInput initialAux auxiliaryInput
  have secondaryConsequence : NegLocalValueFunctionalBoundsOfGrowth := st.secondaryConsequence infinite_depth_scaling_laws hLocalShift
  have hTop11 : LocalValueUpperBoundOfGrowth := st.hTop11 infinite_depth_scaling_laws bounded_filtration_laws hLocalShift stage_reduction secondaryConsequence
  have combinedInitialStep : expansionWeightedLowerBound := st.combinedInitialStep infinite_depth_scaling_laws initialInput hInitialConsequence initialStep firstConsequence auxiliaryInput secondConsequence
  have secondarySideConsequence : smallShearDisplacementExistence := st.secondarySideConsequence infinite_depth_scaling_laws initialInput initialAux sideInput hLocalShift
  have combinedInitialConsequence : towerPointComparisonBounds := st.combinedInitialConsequence infinite_depth_scaling_laws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence
  have combinedStepConsequence : towerPointShearDisplacementBound := st.combinedStepConsequence infinite_depth_scaling_laws initialInput firstConsequence auxiliaryInput secondConsequence stepInput
  have initialSideConsequence : exponentBoundsAndShearRenamings := st.initialSideConsequence infinite_depth_scaling_laws initialInput initialAux sideInput
  have independentInput : nearFixedUnderInverseRenaming := st.independentInput infinite_depth_scaling_laws
  have hPairedProcess : ScaledShearNondegeneracyAndTranslation := st.hPairedProcess infinite_depth_scaling_laws
  have auxiliaryStep : reductionStabilizerLaws := st.auxiliaryStep infinite_depth_scaling_laws hPairedProcess
  have hWeightedDegree2 : weightedDegreeLowerBound := st.hWeightedDegree2 infinite_depth_scaling_laws initialInput hInitialConsequence bounded_filtration_laws firstConsequence auxiliaryInput secondConsequence
  have firstStepConsequence : existsStepWithValueLowerBound := st.firstStepConsequence infinite_depth_scaling_laws bounded_filtration_laws firstConsequence
  have hFrameEvaluation : frameEvaluationExistence := st.hFrameEvaluation infinite_depth_scaling_laws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence bounded_filtration_laws firstStepConsequence
  have linkedConsequence : scaledStepReductionEstimate := st.linkedConsequence infinite_depth_scaling_laws hInitialConsequence bounded_filtration_laws hPairedProcess
  have jointInput : reductionApproximationLatticeLaws := st.jointInput infinite_depth_scaling_laws
  have initialJointConsequence : LocalApproximationLatticeLaws := st.initialJointConsequence infinite_depth_scaling_laws initialInput auxiliaryInput jointInput
  have linkedStepConsequence : frameEvaluationReductionEstimates := st.linkedStepConsequence infinite_depth_scaling_laws firstConsequence stepConsequence linkedConsequence jointInput
  have jointConclusion : RenamingControl := st.jointConclusion infinite_depth_scaling_laws auxiliaryStep initialJointConsequence linkedStepConsequence
  have upperBoundConsequence : expressionValueGramUpperBound := st.upperBoundConsequence infinite_depth_scaling_laws bounded_filtration_laws firstConsequence jointConclusion upperBound
  have corner : RectangleThreshold := st.corner infinite_depth_scaling_laws initialInput firstConsequence auxiliaryInput secondConsequence
  have independentConsequence : BoundedExpressionReduction := st.independentConsequence infinite_depth_scaling_laws bounded_filtration_laws independentInput jointConclusion
  have jointStepConsequence : stageValueLowerBound := st.jointStepConsequence infinite_depth_scaling_laws initialJointConsequence linkedStepConsequence
  have congruence : UniformityBounds := st.congruence infinite_depth_scaling_laws initialInput hInitialConsequence bounded_filtration_laws firstConsequence stepConsequence hWeightedDegree2 linkedConsequence initialJointConsequence linkedStepConsequence
  have liouville : Liouville := st.liouville infinite_depth_scaling_laws initialInput firstConsequence stepConsequence auxiliaryInput secondConsequence towerBound5 jointConclusion upperBoundConsequence corner
  have reduction : FrobeniusPointReduction := st.reduction infinite_depth_scaling_laws initialInput auxiliaryInput initialJointConsequence linkedStepConsequence
  have first_ingredient : ExpressionAtomBound := st.first_ingredient infinite_depth_scaling_laws
  have second_ingredient : EvaluationInput := st.second_ingredient infinite_depth_scaling_laws
  have pairedConsequence : BoundedCoreSlope := st.pairedConsequence infinite_depth_scaling_laws first_ingredient second_ingredient
  have hCombined : primeFrameExistenceAvoidingDivisors := combine_scaling_components initialInput initialFirstConsequence uniform_integral_group_laws hLocalShift hTop11 combinedInitialStep
    secondarySideConsequence combinedInitialConsequence combinedStepConsequence initialSideConsequence
  have hCombinedIngredients : BoundedSlopeConclusion := st.hCombinedIngredients infinite_depth_scaling_laws first_ingredient second_ingredient hPairedProcess hCombined hFrameEvaluation independentConsequence jointStepConsequence congruence liouville reduction pairedConsequence
  exact hCombinedIngredients T (frameValueContext S b J t (100 * m ^ 3)) s m Q' ⟨stepTwo _ _ _ _ _ _ pre, stepThree _ _ _ _ _ _ pre,
    stepFour _ _ _ _ _ _ pre, stepFive _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem stageHypotheses_bounds {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hyp : LiftedConstraints.satisfiesStageHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have hmLeCube : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem lifted_constraints_of_scaling_model (model : HasGaussianFiltrationModel) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (st : AuxiliaryParameterEstimates) : LiftedConstraints.uniformLiftedModelRealization importedAuxiliaryConstant := by
  obtain ⟨modelData⟩ := model
  obtain ⟨A⟩ := cone_input_of_imported_model modelData
  obtain ⟨d⟩ := degreeTheory_nonempty A
  intro T s m wf tau hk hA he hN hmN J hIndexJ
  have hyp : LiftedConstraints.satisfiesStageHypotheses T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, hModelBound⟩ := stageHypotheses_bounds hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.auxiliary_constant_growth_bounds infinite_depth_scaling_laws T.n m J nm hIndexJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hScalingBound, hScalingSpec, -⟩ := infinite_depth_scaling_laws.toHeightEstimateModel2
  obtain ⟨W, rfl, -⟩ := hScalingBound d 2000 2000 (DegreeConstants.degree_estimates_two_thousand d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.hStageData infinite_depth_scaling_laws T.n W.b W.C _ W.c₀ W.J W.t W.hGrowth3 hQ hModelBound t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := hScalingSpec W _ s₁ s₂
  exact stage_constraints_of_preliminaries infinite_depth_scaling_laws st ⟨num, c₀ ▸ W.hGrowth3, hQ, n0, hModelBound, t₂, sizes⟩ hyp t₃

end ArithmeticCore.E.InfiniteDepthScaling

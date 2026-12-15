/- Reading edition
Combines all intermediate statement inputs, from gauge and splitting results to frame,
degree and mass gap inputs, to derive the final conjunction of conclusions under two
further hypotheses.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

theorem leading_divisor_bounds_of_inputs
    (asymp_restriction_of_base : GaugeFromMassInput) (serre_uniformity_of_restriction : NormExtensionReduction) (restriction_input_of_base : AffineShiftFromBase) (origin_data_of_base : DoublingFromBase) (refinement_of_base : GradedSplitFromBase) (left_input_of_base : SectionFromBase)
    (right_input_of_base : PlaceFromBase) (hNextStep4 : DiagonalFunctionalStep) (combine_base_inputs : LatticePointFromInputs) (hLiftInput4 : HeightDecompositionStatement) (hSplitInput3 : SplitStatement)
    (hSubSupp : SubspaceCondition) (reduction_of_sub : ForwardStepFromSub) (hFrameData2 : AdaptedBasisStatement2) (frame_condition_of_frames : AdaptedBasisImpliesCoeffBound) (hDeterministic : DeterminismFromFrames)
    (hPairInput3 : MonomialMomentStatement) (hFlagInput : EffectiveDegreeStatement) (reductions_of_frames : BoundedFactorOfInputs) (hStepAux23 : LexOrdersStatement) (hAuxStep3 : AtlasFinitenessInput)
    (coord_dual_of_period : IntersectionPairingReduction) (pair_bound_of_base : CommonExtensionReduction) (local_of_base : LocalDataReduction) (block_sum_of_base : BlockSumReduction) (coord_input_of_base : CurveFactsReduction) (growth_of_step : GrowthFunctionReduction)
    (filtration_pair_of_growth : FiltrationPairReduction) (bounds_of_base : LocalCountReduction) (existence_of_base : DimensionStep) (height_bound_of_local : WittWeightReduction) (degree_input_of_base : TwistedVolumeStepReduction)
    (fixed_degree_of_filtration : StageValueReduction) (restriction_of_fixed_degree : VolumeLowerBoundReduction) (local_refinement_of_base : WeightedChartVolumeReduction) (origin_bound_of_height : WeightLevelOneReduction) (dual_bound_of_origin : SingleShiftInductionReduction)
    (uniform_bound_of_serre : VolumeUpperBoundReduction) (coord_condition_of_base : CommonBaseSetReduction) (reduction_of_frame_condition : LeadingTermReduction) (hTopInput : LeadingCoeffRealization) (top_of_restriction : TopVolumeReduction)
    (lift_of_split : liftStep5) (period_lift_of_lift : CurveDescentReduction) (assemble_top_reduction : NonzeroSectionReduction) (assemble_dual_reduction : FrameHeightStep) (pair_gadget_of_dual_reduction : MinimalFlagEnergyReduction)
    (special_linear_of_valuation : PositivityReduction) (dual_of_special_linear : HodgeIndexReduction) (sub_aux_of_sub : ProjectionTransportReduction) (pair_reduction_of_gadget : ExchangeInvarianceReduction) (sub_reduction_of_pair : ApproxClosureReduction2)
    (restrict_of_sub : ApproxClosureReduction) (hGradingInput2 : FlagSumFormulaStatement) (hGradedFlagInput : GradedFlagStatement) (split_condition_of_base : PairingMeanReduction)
    (generic_sequence_of_restriction : GenericSequenceReduction) (small_of_generic_sequence : GrowthRateReduction) (dual_pair_bound_of_reduction : AuxPolynomialReduction) (graded_bound_of_small : SemistableInequalityReduction) (hFlagBoundInput : CountingPrinciple)
    (count_of_top_reduction : RankTwoPolynomialReduction) (graded_count_of_reductions : RankTwoLineReduction) (sub_of_special_linear : LineNegativityReduction) (sub_condition_of_reduction : TopDegreeReduction) (hValuationInput3 : FlagCharacterizationStatement)
    (valuation_reduction_of_power : LeadingDivisorReduction) (assemble_final_bound : QuadraticBoundAssembly) :
    GaloisBasis → TopCharacteristicQuadraticBound → LeadingDivisorExistence ∧ LeadingDivisorQuadraticBound := fun k hAssemblyInput => by
  have hBase : Base := ⟨k.saturated_of_lift_base, k.degreeSub⟩
  have hKernelSpec : SupNormDegreeFormula := restriction_input_of_base hBase
  have hRestriction : CoefficientNormProperties := asymp_restriction_of_base hBase hKernelSpec
  have hDerived : NormExtensionProperty := serre_uniformity_of_restriction hBase hRestriction
  have hComponent : ShiftDoublingSplit := origin_data_of_base hBase
  have hPeriodAux : GradedProjectionSplit := refinement_of_base hBase
  have hLeftInput2 : PositiveMeanSection := left_input_of_base hBase
  have hRightInput2 : PlaceDominatesSubring := right_input_of_base hBase
  have hPairInput : FiniteHyperplaneAvoidance2 := hNextStep4 hBase
  have hCombinedInput5 : NonzeroLatticePoint := combine_base_inputs hBase hLeftInput2 hRightInput2
  have hLiftAux10 : NonconstantRepresentation := hLiftInput4
  have hSubAux : UniformRepresentability := hSplitInput3
  have hSub : Sub := hSubSupp
  have hSubReduction : ForwardStepUnique := reduction_of_sub hSub
  have hBaseFact : ExistsAdaptedLatticeBasis := hFrameData2
  have hFrameCondition : CoefficientValuationBound := frame_condition_of_frames hBaseFact
  have hPairData : LeadingDivisorSumInvariance := hDeterministic hBaseFact
  have hPairAux8 : MonomialMomentIdentity := hPairInput3
  have hFlagAux : EffectiveDegreeBound := hFlagInput
  have hReductions : BranchFactorization := reductions_of_frames hSubReduction hBaseFact
  have hWeightAux : ExistLexOrders := hStepAux23
  have hPeriod : ExistenceOfCompatibleCover := hAuxStep3 hBase
  have hPairBound : PlaceValuationCompatibility := pair_bound_of_base hBase
  have hEAux : EvaluationSurjectivity := block_sum_of_base hBase
  have hArithmetic : CurveDivisorFacts := coord_input_of_base hBase
  have formHeight : IntersectionPairingAxioms := coord_dual_of_period hBase hPeriod hArithmetic
  have hLocal : LocalData := local_of_base hBase hRightInput2 hArithmetic hPairBound
  have hLevelAux : Good := growth_of_step hBase hPairInput hArithmetic
  have hLevelSpec : EquivariantFiltrationPair := filtration_pair_of_growth hBase hArithmetic hPairBound hLevelAux
  have hBounds4 : FinitelyManyBadConstants := bounds_of_base hBase hArithmetic
  have hTopInput2 : SectionSpaceDimensionBounds := existence_of_base hBase hRightInput2
  have hCombined : WittWeightAtLeast := height_bound_of_local hBase hKernelSpec hEAux hArithmetic hLocal hBounds4 hTopInput2
  have hDegreeInput4 : TwistedVolumeLowerStep := degree_input_of_base hBase hKernelSpec hEAux hArithmetic hTopInput2
  have hExactAux : StageValueMonotonicity := fixed_degree_of_filtration hBase hArithmetic hLocal hLevelSpec hDegreeInput4
  have hDegreeRestriction : MultiDegreeVolumeLowerBound := restriction_of_fixed_degree hBase hRestriction hArithmetic hLocal hTopInput2 hExactAux
  have hRightAux : FiltrationDimensionBound := local_refinement_of_base hBase hRightInput2 hPeriodAux hLocal hTopInput2
  have hFinalAux : WeightIsOne := origin_bound_of_height formHeight hComponent hRightAux hCombined
  have hDualBound : ShiftVolumeTransferAll := dual_bound_of_origin formHeight hFinalAux
  have hUniformBound10 : MultiDegreeVolumeUpperBound := uniform_bound_of_serre hBase hDerived hArithmetic hLocal hExactAux hDualBound hCombined
  have hCoordCondition3 : CommonBaseSetExists := coord_condition_of_base hBase hArithmetic
  have hFrameReduction : PolynomialLatticeLocalData := reduction_of_frame_condition hFrameCondition
  have hTopAux : CoefficientRealization := hTopInput
  have hTop : Top := top_of_restriction hBase hRestriction hFrameReduction hTopAux hRightAux hDegreeRestriction
  have hLift : Lift := lift_of_split formHeight hLiftAux10 hSubAux hSub
  have hPeriodLift : CurveSubfieldDescent := period_lift_of_lift hBase hPeriod hLift
  have hTopReduction : NonzeroSectionExists := assemble_top_reduction hBase hCombinedInput5 hLiftAux10 hPeriodLift hCoordCondition3 hFrameReduction hTop hDualBound
  have dualReduction : FrameHeightBounds := assemble_dual_reduction hBase hLiftAux10 hArithmetic hLocal hPeriodLift hCoordCondition3 hFrameReduction hTop hRightAux hUniformBound10
  have hTopAux2 : SelfIntersectionMinimality := pair_gadget_of_dual_reduction hPairData hPairAux8 dualReduction
  have hReduced : PositiveImpliesEffective := special_linear_of_valuation hWeightAux hTopReduction
  have hOrbit : HodgeIndexProperty := dual_of_special_linear formHeight hReduced
  have hSubAux2 : ProjectionStepTransport := sub_aux_of_sub hSub
  have hPairReduction : ExchangeInvariance := pair_reduction_of_gadget hWeightAux hSubAux2 hPairData hTopAux2
  have hSubPairReduction : ApproxClosureExists2 := sub_reduction_of_pair hSubReduction hPairReduction
  have hSubConseq : ApproxClosureExists := restrict_of_sub hSubAux2
  have hGrading : FlagSumFormula := hGradingInput2
  have hDefinable : EffectiveDivisorHeightBound := hGradedFlagInput
  have hSplitCondition : PairingMeanFormula := split_condition_of_base hBase hArithmetic hSubAux
  have hGenericSequence : IsGenericCurve := generic_sequence_of_restriction hBase hRestriction hSubReduction hSplitCondition
  have hRestrictAux : GrowthRateBound := small_of_generic_sequence hBase hRestriction hGenericSequence
  have hDualPairBound : AuxPolynomialExistence := dual_pair_bound_of_reduction formHeight hPairAux8 hTopReduction
  have hGradedBound : SemistableSlopeInequality := graded_bound_of_small formHeight hWeightAux hSubReduction hDefinable hGrading hRestrictAux hFlagAux hDualPairBound
  have hPrelim : Count2 := hFlagBoundInput
  have hReductionCount : RankTwoAuxPolynomial := count_of_top_reduction hPrelim hTopReduction
  have hGradedCount : RankTwoLineSubspaces := graded_count_of_reductions hWeightAux hSubReduction hDefinable hGrading hRestrictAux hReductions hReductionCount
  have hLinearSub : LineSubspaceNegativity := sub_of_special_linear hSubReduction hReduced
  have hSubCondition : TopDegreeMaximality := sub_condition_of_reduction hSubReduction
  have hValuationAux6 : FlagCharacterization := hValuationInput3
  have hValuationReduction : LeadingDivisorExistence := valuation_reduction_of_power hWeightAux hSubReduction hValuationAux6
  have hFinalBound8 : LeadingDivisorQuadraticBound := assemble_final_bound hAssemblyInput formHeight hOrbit hWeightAux hSubReduction hValuationAux6 hSubPairReduction hSubConseq hGrading hRestrictAux hGradedBound hGradedCount hLinearSub hSubCondition
  exact ⟨hValuationReduction, hFinalBound8⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

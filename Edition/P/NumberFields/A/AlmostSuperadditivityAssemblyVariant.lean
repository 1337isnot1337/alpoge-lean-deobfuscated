/- Reading edition
Variant assembly that combines arithmetic, extension, counting, presentation, level and
several auxiliary inputs with a smaller bundle of slope hypotheses to prove the almost
superadditive statement.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.Arithmetic.L.LiftedConstraintsFromScalingModel

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

theorem combine_scaling_components (hChainIndex : layeredChainIndexLaws) (ref : boundedProductExpansionExistence) (good : ExistsGrowthPrimeAvoidingDivisor) (localShiftPoint : ForwardChainAndDisplacementOfGrowth) (top : LocalValueUpperBoundOfGrowth)
    (auxiliary_structure_of_components : expansionWeightedLowerBound) (small : smallShearDisplacementExistence) (upperRay : towerPointComparisonBounds) (shearMatrix : towerPointShearDisplacementBound) (exists_uniform_gram_eq : exponentBoundsAndShearRenamings) :
    primeFrameExistenceAvoidingDivisors := by
  intro A n ι _ _ K dep τ hK sh hShape M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, hm, clean⟩ := good K dep τ hK.num sh R hShape M hc hM hM'
  obtain ⟨hEntrywise, mv, hMvSpec, off⟩ := exists_uniform_gram_eq K dep τ hK.num sh R q m hq
  have r := hChainIndex K dep τ hK.num sh
  refine ⟨⟨q, R.point2 q m, R.F, budget K dep τ ∘ base_proof K dep τ, fun l => m * slotExponent K τ l, mv, hq.le,
    ((A.bracket2 q).center_properties _ 0).2.1, R.geodesicProfile, fun α => ⟨(r.kind.2 α ▸ (r.size (base_proof K dep τ α)).1 :), (r.size _).2⟩, hEntrywise, hMvSpec,
    fun z hz => (off z hz).2.2,
    (localShiftPoint K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, auxiliary_structure_of_components K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, hm, fun ω hω hτ => ⟨R.towerSpan q m ω, ((A.bracket2 q).center_properties _ 0).2.1,
    upperRay K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp => ?_⟩⟩
  have two := off z fun l I => (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact shearMatrix K dep τ hK.num sh R q m hq ω z _ (fun l h => h.elim (supp l) (two.1 l)) two.2.1

structure SlopeInputs : Prop where
  hSlopeInput : ModelBoundsFromWittCounts
  log_house_product_and_norm_bounds : LogHouseAndNormEstimates
  transfer : SlopeEstimateImplication
  hSlopeAux : BlockGramDistanceBounds
  hSlopeBase : ModelPointGeometryReduction
  hSlopeStep : RepresentationTransportReduction
  hSlopeControl : CoordinateShiftProfileReduction
  hSlopeEstimate2 : ScaledSumProfileReduction
  hSlopeTransfer : CommonPrimeTransferReduction
  hStepTransfer : RepresentationDistanceReduction
  hSlopeIntermediate : BoundedIntegerReduction
  hBaseIntermediate : RowShearReduction
  hBaseTransfer : ModularInputReduction
  midpoint : CenteredDistanceComparisonReduction
  hBaseStep : DirectSumRepresentationReduction
  hSlopePrelim : ConeHalvingDistanceBound
  hSlopeData : RecursiveScaleBounds
  hSlopeCount : ModelExistenceFromWittCounts

theorem main_of_inputs2 (arith : ∃ A : ArithmeticModel, FrobeniusInvariantImageDimension A) (extend : jetExtensionStatement) (additionLawsExistIff : allDataBoxEstimates) (hCountingInput : WittHomCountBounds)
    (constant_taylor_jet_closure : ConstantTaylorJetClosure) (hHouseAux : DifferentPowerGivesConstantJet) (divisible_trace_dual_frame_exists : divisibleTraceDualFrameExistence) (reduced_basis_exists : LatticeBasisAndCoordinateBounds)
    (growth_input2 : weightedPresentationStatement) (level : frobeniusDataWithWittEstimates) (bounded_slope_input : SlopeInputs)
    (st : AuxiliaryParameterEstimates) : MainStatement4 := by
  have hSlopeInput : ForMostGoodPrimesLawsHold := bounded_slope_input.hSlopeInput hCountingInput
  have log_house_product_and_norm_bounds : LogNormAndHouseBounds := bounded_slope_input.log_house_product_and_norm_bounds
  have transfer : HeightTransfer2 := bounded_slope_input.transfer hSlopeInput
  have hSlopeAux : WeightedBoundEstimates := bounded_slope_input.hSlopeAux
  have hSlopeBase : ModelPointGeometry := bounded_slope_input.hSlopeBase
  have hSlopeStep : FrameApproximationLawsHold := bounded_slope_input.hSlopeStep
  have hSlopeControl : CoordinateShiftProfileEstimates := bounded_slope_input.hSlopeControl
  have hSlopeEstimate2 : ScaledSumProfileEstimates := bounded_slope_input.hSlopeEstimate2
  have hSlopeTransfer : WeightedPairingAndNormEstimates := bounded_slope_input.hSlopeTransfer hSlopeInput transfer hSlopeBase
  have hStepTransfer : RepresentationDistanceTransfer := bounded_slope_input.hStepTransfer hSlopeInput transfer hSlopeBase hSlopeStep
  have hSlopeIntermediate : GenericFiberReductionEstimate := bounded_slope_input.hSlopeIntermediate hSlopeInput log_house_product_and_norm_bounds
  have hBaseIntermediate : RowShearEstimates := bounded_slope_input.hBaseIntermediate hSlopeInput hSlopeBase hSlopeIntermediate
  have hBaseTransfer : NearFixedApproxLawsHold := bounded_slope_input.hBaseTransfer hSlopeInput transfer hSlopeBase
  have hTransfer : IteratedLiftingWithRetainedIndices :=
    st.comparisonProperty2 transfer (st.transferProperty hSlopeInput transfer st.relabel_preserves_independence (st.compatibility4 st.relabel_preserves_independence))
  have midpoint : BusemannDistance := bounded_slope_input.midpoint
  have hBaseStep : localApproxSumStatement := bounded_slope_input.hBaseStep hSlopeBase hSlopeStep
  have hSlopePrelim : midpointContractionStatement := bounded_slope_input.hSlopePrelim
  have hSlopeData : preliminaryHeightsStatement := bounded_slope_input.hSlopeData
  have hSlopeCount : IntervalModelExistenceOverFrobenius := bounded_slope_input.hSlopeCount hCountingInput
  have finish : WittRepresentationTransfer := st.finish hSlopeInput hSlopeAux hSlopeBase hSlopeStep
  have hBaseFinish : BasicLiftProperties := st.hBaseFinish hSlopeInput hSlopeBase hSlopeStep hSlopeControl finish
  have hTransferFinish : ScaleAssembly := st.hTransferFinish hSlopeInput transfer hSlopeControl hBaseStep finish
  have hPrelimFinish : AdjacentLevelShearLift := st.hPrelimFinish hSlopeInput log_house_product_and_norm_bounds hSlopeBase hSlopeStep hSlopeControl hSlopeIntermediate hSlopePrelim finish
  have hStepFinish2 : LiftDistance := st.hStepFinish2 hSlopeInput hSlopeAux hSlopeBase hSlopeStep hSlopeControl hStepTransfer finish
  have hStepFinish : LiftOfScaledSumLift := st.hStepFinish hSlopeInput hSlopeStep hSlopeControl hSlopeEstimate2 finish
  have omega_exists : monomialBasisExists := st.omega_exists constant_taylor_jet_closure hHouseAux divisible_trace_dual_frame_exists reduced_basis_exists
  have bounded_exponent_order_properties : LevelWeightNormAndMassLaws := st.bounded_exponent_order_properties
  have hOrderAux3 : OrderRespectingMatrixInvariance := st.hOrderAux3 bounded_exponent_order_properties
  have swapAt : UnitScaleAndSwapInvariance := st.swapAt hSlopeBase bounded_exponent_order_properties
  have hBaseOrder : ShearedFiltrationGeometryHolds := st.hBaseOrder hSlopeBase bounded_exponent_order_properties
  have bounded_block_shear : BoundedBlockShear := st.bounded_block_shear hSlopeControl
  have hIntermediateOrder : ShiftedInterpolationLift := st.hIntermediateOrder hSlopeInput hBaseIntermediate bounded_exponent_order_properties
  have hOrderTransfer : TransferBound := st.hOrderTransfer hSlopeInput log_house_product_and_norm_bounds hSlopeStep hSlopeControl hSlopeTransfer hSlopeAux swapAt hIntermediateOrder
  have hStageBase : AveragedHeightBound := st.hStageBase
  have hSlopeReduction : CutParameterBounds := st.hSlopeReduction hSlopeInput log_house_product_and_norm_bounds hSlopeBase hSlopeStep hSlopeControl hSlopeTransfer
    hSlopeAux hSlopePrelim finish bounded_exponent_order_properties hBaseOrder hIntermediateOrder hOrderTransfer hStageBase
  have hSlopeFinish : LiftParameterBounds := st.hSlopeFinish hSlopeInput log_house_product_and_norm_bounds hSlopeStep hSlopeControl hSlopeTransfer hSlopeAux finish
    bounded_exponent_order_properties swapAt hIntermediateOrder hOrderTransfer hStageBase
  have hOrderFinish2 : BasicOrderLiftProperties := st.hOrderFinish2 hSlopeInput hSlopeStep hSlopeControl finish hBaseFinish hTransferFinish bounded_exponent_order_properties hOrderAux3
  have hCombinedOrder : DecrementOrderLift := st.hCombinedOrder log_house_product_and_norm_bounds hBaseFinish hStepFinish2 bounded_exponent_order_properties bounded_block_shear hSlopeFinish hOrderFinish2
  have hCombinedFinish : SingleCoordHalvingStep := st.hCombinedFinish hBaseFinish hTransferFinish hPrelimFinish hStepFinish2 hStepFinish
  have hIntAll : IteratedSingleCoordLift := st.hIntAll hBaseFinish hCombinedFinish
  have hOrderFinish : SubsetMonomialOrderLift := st.hOrderFinish hBaseFinish bounded_exponent_order_properties bounded_block_shear hSlopeReduction hOrderFinish2
  have hOrderConclusion : FlagPrimeSelection := st.hOrderConclusion hOrderFinish hCombinedOrder hOrderFinish2
  have hFinalOrder : PrimeSelectionAlongChain := st.hFinalOrder constant_taylor_jet_closure log_house_product_and_norm_bounds bounded_exponent_order_properties bounded_block_shear hSlopeFinish hCombinedOrder hOrderConclusion
    (st.baseProperty hCombinedOrder hOrderFinish2)
    hOrderFinish2
  have bounded_filtration_laws : UniversalFiltrationBounds := st.bounded_filtration_laws transfer
  have firstConsequence : UniversalLocalFactorNetworkLaws := st.firstConsequence hSlopeInput transfer hSlopeBase hSlopeStep hBaseTransfer bounded_filtration_laws
  have hStageInput : ShearFrameLaws := st.hStageInput
  have hBaseStage : LocalFactorNetworkZeroExtension := st.hBaseStage hSlopeInput hSlopeBase firstConsequence hStageInput
  have stepConsequence : pairedWeightShearInvariance := st.stepConsequence firstConsequence hStageInput
  have hStageReduction : ProfileRenaming := st.hStageReduction hSlopeControl
  have secondConsequence : representationMetricEstimates := st.secondConsequence hSlopeInput hSlopeAux hSlopeStep hSlopeTransfer bounded_filtration_laws
  have extraInput : singleStepContractionLaws := st.extraInput
  have hStepStage : hasBoundedWittRepresentatives := st.hStepStage hSlopeInput hSlopeBase hSlopeStep hStepTransfer hStageInput
  have hIntermediateStep : GenericFiberShearLocalFactorNetwork := st.hIntermediateStep hSlopeInput log_house_product_and_norm_bounds hSlopeStep hBaseIntermediate
  have combinedConsequence : IntegralRepresentation := st.combinedConsequence hSlopeInput log_house_product_and_norm_bounds firstConsequence hStageInput hStageReduction secondConsequence hIntermediateStep
  have slope_transfer : DisjointScaleTransfer := st.slope_transfer hSlopeInput transfer hSlopeBase hSlopeStep bounded_filtration_laws
  have replicate2 : DisjointCopySystem := st.replicate2 bounded_filtration_laws firstConsequence hStageReduction secondConsequence slope_transfer
  have upperBound : upperLengthBound := st.upperBound
  have towerBound5 : localLiouvilleInequality := st.towerBound5
  have initialInput : layeredChainIndexLaws := st.initialInput
  have initialAux : layeredChainShearLaws := st.initialAux initialInput
  have hInitialConsequence : layeredWeightEstimates := st.hInitialConsequence hSlopeAux initialInput
  have initialStep : supportedWeightExtensionBound := st.initialStep hSlopeAux initialInput hInitialConsequence
  have initialFirstConsequence : boundedProductExpansionExistence := st.initialFirstConsequence initialInput hStepStage hBaseStage replicate2
  have uniform_integral_group_laws : ExistsGrowthPrimeAvoidingDivisor := st.uniform_integral_group_laws hSlopeInput transfer initialInput bounded_filtration_laws combinedConsequence
  have initialExtraConsequence : LayeredContractionConclusion := st.initialExtraConsequence initialInput extraInput
  have hLocalShift : ForwardChainAndDisplacementOfGrowth := st.hLocalShift initialInput hInitialConsequence firstConsequence hStageReduction secondConsequence extraInput initialExtraConsequence
  have stage_reduction : RenamedShearBound := st.stage_reduction hSlopeInput st.slope_estimate_of_combined_bounds initialInput initialAux hStageReduction
  have quartic_height_constant_bounds_holds : LocalPairingBoundOfApproxInvariance := st.quartic_height_constant_bounds_holds midpoint hInitialConsequence
  have secondaryConsequence : NegLocalValueFunctionalBoundsOfGrowth := st.secondaryConsequence hLocalShift quartic_height_constant_bounds_holds
  have hTop11 : LocalValueUpperBoundOfGrowth := st.hTop11 (st.structureProperty hSlopeInput) hTransfer bounded_filtration_laws hLocalShift stage_reduction secondaryConsequence
  have combinedInitialStep : expansionWeightedLowerBound := st.combinedInitialStep initialInput hInitialConsequence initialStep hBaseStage hStageReduction secondConsequence
  have secondarySideConsequence : smallShearDisplacementExistence := st.secondarySideConsequence initialInput initialAux hStageReduction hLocalShift
  have combinedInitialConsequence : towerPointComparisonBounds := st.combinedInitialConsequence initialInput hInitialConsequence firstConsequence hStageReduction secondConsequence
  have combinedStepConsequence : towerPointShearDisplacementBound := st.combinedStepConsequence initialInput firstConsequence hStageInput hStageReduction secondConsequence
  have initialSideConsequence : exponentBoundsAndShearRenamings := st.initialSideConsequence initialInput initialAux hStageReduction
  have auxiliaryStep : reductionStabilizerLaws := st.auxiliaryStep hSlopeBase hStageInput
  have hWeightedDegree2 : weightedDegreeLowerBound := st.hWeightedDegree2 hBaseTransfer initialInput hInitialConsequence bounded_filtration_laws firstConsequence hStageReduction secondConsequence
  have firstStepConsequence : existsStepWithValueLowerBound := st.firstStepConsequence hBaseTransfer bounded_filtration_laws firstConsequence
  have hFrameEvaluation : frameEvaluationExistence := st.hFrameEvaluation initialInput hInitialConsequence hStepStage firstConsequence hStageReduction secondConsequence bounded_filtration_laws firstStepConsequence
  have linkedConsequence : scaledStepReductionEstimate := st.linkedConsequence hSlopeInput hSlopeBase hSlopeStep bounded_filtration_laws
  have jointInput : reductionApproximationLatticeLaws := st.jointInput hSlopeInput
  have initialJointConsequence : LocalApproximationLatticeLaws := st.initialJointConsequence hSlopeInput initialInput hStageReduction jointInput
  have linkedStepConsequence : frameEvaluationReductionEstimates := st.linkedStepConsequence firstConsequence hStageInput stepConsequence linkedConsequence jointInput
  have jointConclusion : RenamingControl := st.jointConclusion hSlopeInput auxiliaryStep initialJointConsequence linkedStepConsequence
  have upperBoundConsequence : expressionValueGramUpperBound := st.upperBoundConsequence hBaseTransfer bounded_filtration_laws firstConsequence jointConclusion upperBound
  have corner : RectangleThreshold := st.corner hSlopeAux initialInput firstConsequence hStageInput hStageReduction secondConsequence
  have independentConsequence : BoundedExpressionReduction := st.independentConsequence hBaseTransfer bounded_filtration_laws hStageInput jointConclusion
  have jointStepConsequence : stageValueLowerBound := st.jointStepConsequence hStageInput initialJointConsequence linkedStepConsequence
  have congruence : UniformityBounds := st.congruence log_house_product_and_norm_bounds bounded_filtration_laws firstConsequence hStageInput stepConsequence hIntermediateStep hWeightedDegree2
    linkedConsequence initialJointConsequence linkedStepConsequence
  have liouville : Liouville := st.liouville initialInput firstConsequence hStageInput stepConsequence hStageReduction secondConsequence towerBound5
    jointConclusion upperBoundConsequence corner
  have reduction : FrobeniusPointReduction := st.reduction hSlopeInput log_house_product_and_norm_bounds initialInput hStageReduction initialJointConsequence linkedStepConsequence
  have first_ingredient : ExpressionAtomBound := st.first_ingredient
  have second_ingredient : EvaluationInput := st.second_ingredient constant_taylor_jet_closure log_house_product_and_norm_bounds
  have pairedConsequence : BoundedCoreSlope := st.pairedConsequence log_house_product_and_norm_bounds first_ingredient
  have hPairedProcess : ScaledShearNondegeneracyAndTranslation := st.hPairedProcess hStageInput
  have hCombined : primeFrameExistenceAvoidingDivisors := combine_scaling_components initialInput initialFirstConsequence uniform_integral_group_laws hLocalShift hTop11 combinedInitialStep
    secondarySideConsequence combinedInitialConsequence combinedStepConsequence initialSideConsequence
  have hCombinedIngredients : BoundedSlopeConclusion := st.hCombinedIngredients first_ingredient second_ingredient hPairedProcess hCombined hFrameEvaluation
    independentConsequence jointStepConsequence congruence liouville reduction pairedConsequence
  have hStageAux : ParameterRegimeExists := st.hStageAux
  have hStageData : sizeGridBounds := st.hStageData hSlopeData
  have stepOne : FrameReductionEstimates := st.stepOne
  have hPullbackAux2 : ContextValuationBound := st.hPullbackAux2 stepOne
  have hCountingStage : GridPointsBase := st.hCountingStage hCountingInput hStageData stepOne
  have hCombinedStage : AdmissibleScaleOfFrame := st.hCombinedStage stepOne hPullbackAux2 hCountingStage hIntAll
  have hPullbackInput : FrameValueContextBounds := st.hPullbackInput log_house_product_and_norm_bounds stepOne
  have hStepConclusion3 : FrameContextLaws := st.hStepConclusion3 hSlopeInput log_house_product_and_norm_bounds hSlopeStep hFinalOrder stepOne hPullbackAux2 hCombinedStage
  intro F _ _ T s m J hyp one hPar
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := degreeTheory_nonempty A₀
  obtain ⟨B, dg, hBExt⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.InfiniteDepthScaling.stageHypotheses_bounds hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := hStageAux F T.n m J n0 nm hPar
  obtain ⟨G⟩ := growth_input2 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := omega_exists F T.n n0
  obtain ⟨s₁, s₂⟩ := hStageData F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, hS0Spec, sizes, -, ξ, cont⟩ := level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : LocalExpansionData := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, hSSpec⟩ := hSlopeCount (A := A) S₀ ξ (additionLawsExistIff A) (S₀.hKappaNonneg.trans num.ackermannBound2.2.1) cont
  have pre : FrameReduction (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω := ⟨par, num, hS0Spec, hSSpec, sizes, hBExt⟩
  exact hCombinedIngredients (A := A) T (frameValueContext S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨hPullbackInput pre, (hStepConclusion3 pre).1, (hStepConclusion3 pre).2⟩ hyp one rfl tol

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

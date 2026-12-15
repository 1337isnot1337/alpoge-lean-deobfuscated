/- Reading edition
Assembly variant combining arithmetic, extension, box, counting, basis and presentation
estimates with an alternative level hypothesis and bundled slope inputs to derive the
almost superadditive statement.
-/

import P.NumberFields.P.PrimePowerLiftsToFrobeniusData
import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.Arithmetic.S.StageDimensionAndScaleBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

theorem combine_scaling_components (chainLaws : layeredChainIndexLaws) (ref : boundedProductExpansionExistence) (good : PrimeSelectionExists)
    (localShiftPoint : ChainContractionConclusion) (top : TowerEstimate)
    (auxiliary_structure_of_components : expansionWeightedLowerBound) (small : smallShearDisplacementExistence) (upperRay : towerPointComparisonBounds) (shearMatrix : towerPointShearDisplacementBound)
    (exists_uniform_gram_eq : exponentBoundsAndShearRenamings) :
    primeFrameExistenceAvoidingDivisors := by
  intro A n ι _ _ K dep τ hK sh hShape M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, hm, clean⟩ := good K dep τ hK.num sh R hShape M hc hM hM'
  obtain ⟨hEntrywise, mv, hMvSpec, off⟩ := exists_uniform_gram_eq K dep τ hK.num sh R q m hq
  have r := chainLaws K dep τ hK.num sh
  refine ⟨⟨q, R.point2 q m, R.F, budget K dep ∘ base_proof K dep τ, fun l => m * scaledCeiling K τ l, mv, hq.le,
    ((A.bracket2 q).center_properties _ 0).2.1, R.hFrameFixed2, fun α => ⟨(r.kind.2 α ▸ (r.size (base_proof K dep τ α)).1 :),
        (r.size _).2⟩, hEntrywise, hMvSpec, fun z hz => (off z hz).2,
    (localShiftPoint K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        auxiliary_structure_of_components K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, hm, fun ω hω hτ =>
        ⟨R.towerSpan q m ω, ((A.bracket2 q).center_properties _ 0).2.1,
    upperRay K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shearMatrix K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure SlopeAndTransferHypotheses : Prop where
  inputAux : ModelBoundsFromWittCounts
  baseBound10 : LogHouseAndNormEstimates
  transfer : SlopeEstimateImplication
  modelSetup : BlockGramDistanceBounds
  modelPointGeometry : ModelPointGeometryReduction
  frameApproximation2 : RepresentationTransportReduction
  slopeBase : CoordinateShiftProfileReduction
  slopeAux : ScaledSumProfileReduction
  localShift : CommonPrimeTransferReduction
  geometryStep : RepresentationDistanceReduction
  genericFiberReduction : BoundedIntegerReduction
  intermediateOrder : RowShearReduction
  transferStep4 : ModularInputReduction
  displacement : EquivariantRenamingReduction
  level_step_of_indep_and_displacement : LevelStepLiftingReduction2
  transferAux : IteratedLevelLiftingReduction
  midpoint : CenteredDistanceComparisonReduction
  slopeEstimate2 : DirectSumRepresentationReduction
  baseInput12 : ConeHalvingDistanceBound
  preliminaryHeights : RecursiveScaleBounds
  intervalModel2 : ModelExistenceFromWittCounts

theorem main_of_inputs3 (arith : ∃ A : ArithmeticModel, FrobeniusInvariantImageDimension A) (extend : jetExtensionStatement)
    (additionLawsExistIff : allDataBoxEstimates) (hCountInput6 : WittHomCountBounds)
    (number_field_house_bound : boundedIntegralBasisExistence) (hGenerator7 : weightedPresentationStatement)
    (level : frobeniusDataWithAuxiliaryEstimates) (bounded_slope_input : SlopeAndTransferHypotheses)
    (st : AuxiliaryParameterEstimates) : LatticeRealizationOfStageHypotheses := by
  have inputAux : ForMostGoodPrimesLawsHold := bounded_slope_input.inputAux hCountInput6
  have baseBound10 : LogNormAndHouseBounds := bounded_slope_input.baseBound10
  have transfer : HeightTransfer2 := bounded_slope_input.transfer inputAux
  have modelSetup : WeightedBoundEstimates := bounded_slope_input.modelSetup
  have modelPointGeometry : ModelPointGeometry := bounded_slope_input.modelPointGeometry
  have frameApproximation2 : FrameApproximationLawsHold := bounded_slope_input.frameApproximation2
  have slopeBase : CoordinateShiftProfileEstimates := bounded_slope_input.slopeBase
  have slopeAux : ScaledSumProfileEstimates := bounded_slope_input.slopeAux
  have localShift : WeightedPairingAndNormEstimates := bounded_slope_input.localShift inputAux transfer modelPointGeometry
  have geometryStep : RepresentationDistanceTransfer := bounded_slope_input.geometryStep inputAux transfer modelPointGeometry frameApproximation2
  have genericFiberReduction : GenericFiberReductionEstimate := bounded_slope_input.genericFiberReduction inputAux baseBound10
  have intermediateOrder : RowShearEstimates := bounded_slope_input.intermediateOrder inputAux modelPointGeometry genericFiberReduction
  have transferStep4 : NearFixedApproxLawsHold := bounded_slope_input.transferStep4 inputAux transfer modelPointGeometry
  have displacement : EquivariantRenamingTransfer := bounded_slope_input.displacement
  have level_step_of_indep_and_displacement : LevelStepLifting2 := bounded_slope_input.level_step_of_indep_and_displacement inputAux transfer displacement
  have transferAux : IteratedLevelLifting := bounded_slope_input.transferAux transfer level_step_of_indep_and_displacement
  have midpoint : BusemannDistance := bounded_slope_input.midpoint
  have slopeEstimate2 : localApproxSumStatement := bounded_slope_input.slopeEstimate2 modelPointGeometry frameApproximation2
  have baseInput12 : midpointContractionStatement := bounded_slope_input.baseInput12
  have preliminaryHeights : preliminaryHeightsStatement := bounded_slope_input.preliminaryHeights
  have intervalModel2 : IntervalModelExistenceOverFrobenius := bounded_slope_input.intervalModel2 hCountInput6
  have finish : RepresentationTransfer := st.finish inputAux modelSetup modelPointGeometry frameApproximation2
  have slopeChain : BasicLiftProperties := st.slopeChain inputAux modelPointGeometry frameApproximation2 slopeBase finish
  have hTransferStage : ScaleAssembly := st.hTransferStage inputAux transfer slopeBase slopeEstimate2 finish
  have hSlopeFinish2 : AveragedLift := st.hSlopeFinish2 inputAux baseBound10 modelPointGeometry frameApproximation2 slopeBase genericFiberReduction
      baseInput12 finish
  have finalStep2 : LiftDistance := st.finalStep2 inputAux modelSetup modelPointGeometry frameApproximation2 slopeBase
      geometryStep finish
  have stepFinish : ScaledSumLift := st.stepFinish inputAux frameApproximation2 slopeBase slopeAux finish
  have stepEstimate3 : SpanningBasisExists := st.stepEstimate3 number_field_house_bound
  have stepLimit : LevelWeightNormAndMassLaws := st.stepLimit
  have exponentStep : OrderRespectingMatrixInvariance := st.exponentStep stepLimit
  have swapAt : UnitScaleAndSwapInvariance := st.swapAt modelPointGeometry stepLimit
  have tensorBound2 : ShearedFiltrationGeometryHolds := st.tensorBound2 modelPointGeometry stepLimit
  have stepAux : BoundedBlockShear := st.stepAux slopeBase
  have hStartStep : ShiftedInterpolationLift := st.hStartStep inputAux intermediateOrder stepLimit
  have hSlopeChain : TransferBound := st.hSlopeChain inputAux baseBound10 frameApproximation2 slopeBase localShift modelSetup
      swapAt hStartStep
  have hInitialStage : AveragedHeightBound := st.hInitialStage
  have slopeTransferStep : CutParameterBounds := st.slopeTransferStep inputAux baseBound10 modelPointGeometry frameApproximation2 slopeBase
      localShift
    modelSetup baseInput12 finish stepLimit tensorBound2 hStartStep hSlopeChain hInitialStage
  have slopePrelim : LiftParameterBounds := st.slopePrelim inputAux baseBound10 frameApproximation2 slopeBase localShift
      modelSetup finish
    stepLimit swapAt hStartStep hSlopeChain hInitialStage
  have hFinishStage : BasicOrderLiftProperties := st.hFinishStage inputAux frameApproximation2 slopeBase finish slopeChain hTransferStage
      stepLimit exponentStep
  have chainStep3 : DecrementOrderLift := st.chainStep3 baseBound10 slopeChain finalStep2 stepLimit stepAux
      slopePrelim hFinishStage
  have finishStep : SingleCoordHalvingStep := st.finishStep slopeChain hTransferStage hSlopeFinish2 finalStep2 stepFinish
  have pairedProcess : IteratedSingleCoordLift := st.pairedProcess slopeChain finishStep
  have pairStep2 : SubsetMonomialOrderLift := st.pairStep2 slopeChain stepLimit stepAux slopeTransferStep hFinishStage
  have hCombinedStep4 : MonomialRowOrderLift := st.hCombinedStep4 pairStep2 chainStep3 hFinishStage
  have filtrationLaws : BoundedCoeffRowOrderLift := st.filtrationLaws baseBound10 stepLimit stepAux slopePrelim chainStep3
      hCombinedStep4
    hFinishStage
  have hTransfer72 : ValueContextBounds := st.hTransfer72 transfer
  have hStageTransfer2 : ValueRepresentation := st.hStageTransfer2 inputAux transfer modelPointGeometry frameApproximation2 transferStep4 hTransfer72
  have representationInput : ShearFrameLaws := st.representationInput
  have pairedRep : PairedRepresentation := st.pairedRep inputAux modelPointGeometry hStageTransfer2 representationInput
  have hReductionInput8 : pairedWeightShearInvariance := st.hReductionInput8 hStageTransfer2 representationInput
  have slopeControlStep : ProfileRenaming := st.slopeControlStep slopeBase
  have preAux : representationMetricEstimates := st.preAux inputAux modelSetup frameApproximation2 localShift hTransfer72
  have hSetup34 : singleStepContractionLaws := st.hSetup34
  have expansionInput2 : hasBoundedWittRepresentatives := st.expansionInput2 inputAux modelPointGeometry frameApproximation2 geometryStep representationInput
  have slopeStep : ArithmeticShearEstimate := st.slopeStep inputAux baseBound10 frameApproximation2 intermediateOrder
  have hIntegralRep : IntegralRepresentation := st.hIntegralRep inputAux baseBound10 hStageTransfer2 representationInput slopeControlStep preAux slopeStep
  have filtrationStep2 : DisjointScaleTransfer := st.filtrationStep2 inputAux transfer frameApproximation2 slopeEstimate2 hTransfer72
  have replicate2 : DisjointCopySystem := st.replicate2 hTransfer72 hStageTransfer2 slopeControlStep preAux filtrationStep2
  have upperBound : upperLengthBound := st.upperBound
  have hPrelim5 : localLiouvilleInequality := st.hPrelim5
  have hInitialBound8 : layeredChainIndexLaws := st.hInitialBound8
  have hInputBound6 : layeredChainShearLaws := st.hInputBound6 hInitialBound8
  have hAuxInput21 : layeredWeightEstimates := st.hAuxInput21 modelSetup hInitialBound8
  have hLiftStage : supportedWeightExtensionBound := st.hLiftStage modelSetup hInitialBound8 hAuxInput21
  have hBaseStep11 : boundedProductExpansionExistence := st.hBaseStep11 hInitialBound8 expansionInput2 pairedRep replicate2
  have hRepresentation14 : PrimeSelectionExists := st.hRepresentation14 inputAux transfer hInitialBound8 hTransfer72 hIntegralRep
  have hSetupBound2 : LayeredContractionConclusion := st.hSetupBound2 hInitialBound8 hSetup34
  have hMainBound14 : ChainContractionConclusion := st.hMainBound14 hInitialBound8 hAuxInput21 hStageTransfer2 slopeControlStep preAux
      hSetup34 hSetupBound2
  have hMidStage : RenamedShearBound := st.hMidStage inputAux hInitialBound8 hInputBound6 slopeControlStep
  have midpointBound : FrobeniusValueBound := st.midpointBound midpoint hAuxInput21
  have hMidBound4 : TowerHeightBound2 := st.hMidBound4 hMainBound14 midpointBound
  have hCornerStage : TowerEstimate := st.hCornerStage transferStep4 transferAux hTransfer72 hMainBound14 hMidStage
      hMidBound4
  have hLiftBound12 : expansionWeightedLowerBound := st.hLiftBound12 hInitialBound8 hAuxInput21 hLiftStage pairedRep slopeControlStep preAux
  have hHeightBound72 : smallShearDisplacementExistence := st.hHeightBound72 hInitialBound8 hInputBound6 slopeControlStep hMainBound14
  have hHeightStage2 : towerPointComparisonBounds := st.hHeightStage2 hInitialBound8 hAuxInput21 hStageTransfer2 slopeControlStep preAux
  have hStageBound7 : towerPointShearDisplacementBound := st.hStageBound7 hInitialBound8 hStageTransfer2 representationInput slopeControlStep preAux
  have hDegreeStage : exponentBoundsAndShearRenamings := st.hDegreeStage hInitialBound8 hInputBound6 slopeControlStep
  have hSlopeBound3 : reductionStabilizerLaws := st.hSlopeBound3 modelPointGeometry representationInput
  have hBaseLift2 : weightedDegreeLowerBound := st.hBaseLift2 transferStep4 hInitialBound8 hAuxInput21 hTransfer72 hStageTransfer2
      slopeControlStep preAux
  have hBaseBound15 : existsStepWithValueLowerBound := st.hBaseBound15 transferStep4 hTransfer72 hStageTransfer2
  have hDescent16 : frameEvaluationExistence := st.hDescent16 hInitialBound8 hAuxInput21 expansionInput2 hStageTransfer2 slopeControlStep preAux hTransfer72
      hBaseBound15
  have hSlopeTransfer2 : scaledStepReductionEstimate := st.hSlopeTransfer2 inputAux modelPointGeometry frameApproximation2 hTransfer72
  have hAuxStage : reductionApproximationLatticeLaws := st.hAuxStage inputAux
  have hInputStage : LocalApproximationLatticeLaws := st.hInputStage inputAux hInitialBound8 slopeControlStep hAuxStage
  have hCompareStage : frameEvaluationReductionEstimates := st.hCompareStage hStageTransfer2 representationInput hReductionInput8 hSlopeTransfer2 hAuxStage
  have hUpperStep : RenamingControl := st.hUpperStep inputAux hSlopeBound3 hInputStage hCompareStage
  have hUpperStage : expressionValueGramUpperBound := st.hUpperStage transferStep4 hTransfer72 hStageTransfer2 hUpperStep upperBound
  have corner : RectangleThreshold := st.corner modelSetup hInitialBound8 hStageTransfer2 representationInput slopeControlStep preAux
  have hUpperInput : BoundedExpressionReduction := st.hUpperInput transferStep4 hTransfer72 representationInput hUpperStep
  have hCongruenceInput : stageValueLowerBound := st.hCongruenceInput representationInput hInputStage hCompareStage
  have congruence : UniformityBounds := st.congruence baseBound10 hTransfer72 hStageTransfer2 representationInput hReductionInput8 slopeStep
      hBaseLift2
    hSlopeTransfer2 hInputStage hCompareStage
  have liouville : Liouville := st.liouville hInitialBound8 hStageTransfer2 representationInput hReductionInput8 slopeControlStep preAux
      hPrelim5
    hUpperStep hUpperStage corner
  have reduction : FrobeniusPointReduction := st.reduction inputAux baseBound10 hInitialBound8 slopeControlStep hInputStage
      hCompareStage
  have hOrderBase4 : ExpressionAtomBound := st.hOrderBase4
  have hPrelimBound2 : EvaluationInput := st.hPrelimBound2
  have pairedConsequence : BoundedCoreSlope := st.pairedConsequence baseBound10 hOrderBase4
  have hStageCheck : ScaledShearNondegeneracyAndTranslation := st.hStageCheck representationInput
  have hDerived : primeFrameExistenceAvoidingDivisors := combine_scaling_components hInitialBound8 hBaseStep11 hRepresentation14 hMainBound14
      hCornerStage hLiftBound12
    hHeightBound72 hHeightStage2 hStageBound7 hDegreeStage
  have hFinalStep15 : BoundedSlopeConclusion := st.hFinalStep15 hOrderBase4 hPrelimBound2 hStageCheck hDerived
      hDescent16
    hUpperInput hCongruenceInput congruence liouville reduction pairedConsequence
  have chartBounds : AuxiliaryParameterExistence := st.chartBounds
  have chartSize : AuxiliarySizeBounds := st.chartSize preliminaryHeights
  have hCountBase : FrameReductionEstimates := st.hCountBase
  have presentation2 : LiftContextBounds := st.presentation2 hCountBase
  have auxSizes : BaseAtAuxiliarySizes := st.auxSizes hCountInput6 chartSize hCountBase
  have liftCondition : PresentationLiftCondition := st.liftCondition hCountBase presentation2 auxSizes pairedProcess
  have hOrderStep3 : FrameValueContextBounds := st.hOrderStep3 baseBound10 hCountBase
  have hOrderStage : FrameRepresentationConditions := st.hOrderStage inputAux baseBound10 frameApproximation2 slopeChain filtrationLaws hCountBase
      presentation2
    auxSizes liftCondition
  intro F _ _ T s m J hyp one hPar
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := degreeTheory_nonempty A₀
  obtain ⟨B, dg, hBExt⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.InfiniteDepthScaling.stageHypotheses_bounds hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := chartBounds F T.n m J n0 nm hPar
  obtain ⟨G⟩ := hGenerator7 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := stepEstimate3 F
  obtain ⟨s₁, s₂⟩ := chartSize F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, hS0Spec, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : LocalExpansionData := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, hSSpec⟩ := intervalModel2 (A := A) S₀ ξ (additionLawsExistIff A) (S₀.kappa_nonneg3.trans num.ackermannBound2.2.1) cont
  have pre : FrameReduction (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, hS0Spec, hSSpec, sizes, hBExt⟩
  exact hFinalStep15 (A := A) T (frameValueContext S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨hOrderStep3 pre, (hOrderStage pre).1, (hOrderStage pre).2⟩ hyp one rfl tol

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

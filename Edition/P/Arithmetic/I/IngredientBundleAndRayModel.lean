/- Reading edition
Defines the bundle of all step statements, proves existence of Gaussian ray models from a
refined nodal model, and extracts the main cofinite conclusions from the bundle.
-/

import P.Arithmetic.N.NodalReductionStatementCatalog
import P.Arithmetic.D.DegenerationBoundsForCurveFamilies

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open scoped NNReal

structure GaussValuationAndBasisSteps : Prop where
  baseInput7 : GaussNormStep
  localInput6 : GaussPointCriterionStep
  globalInput3 : GaussPolynomialNormStep
  comparisonInput7 : GaussValuationExistsStep
  reductionInput3 : AlgebraicExtensionStep
  auxiliaryInput5 : ValueGroupAlgebraicStep
  fieldData4 : GaussPointRestrictionStep
  ringData : ApproximationFromSmallBasis
  chartData7 : FiniteExtensionsStep
  schemeInput : GaussPointsFiniteStep
  hSchemeData : ReductionOfStandardCharts
  baseConditions : AutomorphismMovesStep
  localConditions : GaloisOrthonormalStep
  globalConditions : FiniteOrthonormalStep
  comparisonData6 : GaussFamilyOrthonormalStep
  reductionData2 : FiniteSubspaceOrthonormalStep
  auxiliaryData5 : TraceCharpolyIntegralStep
  mapData : SimpleRootPolynomialStep
  pointData6 : DerivationBoundRationalStep
  familyData3 : DerivativeIdealStep
  parameterData2 : BoundednessReduction
  degreeData : SingleGaussOrthonormalStep
  coefficientData : ScaledPointsResidueStep
  evaluationData2 : ClosureToolkitStep
  relationData2 : TwistedSupOrthonormalStep
  normalizationData : IntegralOverGaussStep
  boundData2 : CoordinateRingIntegralityStep
  estimateData2 : EnumerationRegularityReduction
  scaleInput2 : NormOfProductStep
  scalingData : NormDeterminantStep
  hScaledData2 : ValuationApproximationReduction
  geometryInput : NormReductionStep
  curveData2 : NormDivisorStep
  planeData : ResidueDiskRootStep
  coordinateData4 : ModelPointsStatement
  polynomialData : PoleDegreeAdditiveStep
  heightData2 : ComponentGermUniquenessReduction
  first4 : DiagonalFunctionalStep
  boxData3 : BranchCentreReduction
  boxBounds : InversionPreservesChartStep
  planePointInput : PowerPerturbationReduction
  planePointsInBox : AuxiliaryConclusionReduction
  planePointEstimate : TangentSolutionStep
  curveEstimate2 : ReductionDimensionStep
  heightEstimate2 : GluedRiemannRochStep
  degreeEstimate : GenusBoundAndLiftingReduction
  coefficientEstimate : NodalReductionConsequencesStep
  evaluationEstimate : LocalBumpFunctionsStep
  localData16 : LocalModelFromCharts
  placeData6 : ApproxClosureGermReduction
  valuationData5 : MonomialDependenceOfInputs
  orderData : NodeLocalRingStep
  localBounds : PartnerValuationStep
  placeBounds2 : NodeProductEquationStep
  valuationBounds2 : NodalShiftInverseStep
  orderBounds : ValuationCentreStep
  second2 : AtlasFinitenessInput
  radicalInput : NodalReductionStatementStep
  localScaleData : SeparatedPoleChoiceStep
  localScaleInput : PoleSumGaussStep
  scaleConditions : PoleSumConverseStep
  scaleBounds3 : PoleSumRegularityStep
  localScaleEstimate : PoleFunctionChartStep
  radicalEstimate : FilteredChartTreeStep
  orderEstimate : FirstMomentLowerBoundReduction
  radicalOrderData : BranchCentreStep
  radicalOrderInput : FrameDifferentOrderStep
  localScaleReduction : LocalUpCountStep
  radicalOrderBoundOfLocalScale : LocalOrderDifferenceBoundReduction
  radicalOrderEstimate : BranchPartitionStep
  localComparison : DisjointBranchGenusStep
  globalComparison : ShiftChainGenusStep
  combinedBounds : RefinedNodalModelStep
  finalReduction2 : GaussianModelTransitiveStep
  setupInput : StableBranchSetStep
  hSetup9 : SetupStep
  initialData8 : CofinitePairGaussStep
  intermediateData2 : CofiniteGaussIntegralityStep
  compatibilityData : CofiniteStabilizerStep
  conclusionInput : CofiniteResidueStep
  conclusionData : CofiniteGoodReductionStep

theorem gaussian_ray_model_exists : GaussianRayModelStep := by
  intro hA hE hN L Ω F _ _ _ _ _ b hb _ X B hB hr
  obtain ⟨S, V, f, hV, hT, hw⟩ := hE L Ω F b hb X B hB hr
  obtain ⟨S', V', hV', hn, hrange, ht⟩ := hN L Ω F b S V hb hV X B f hT
  obtain ⟨sp, par, hM⟩ := hA L Ω F b S' V' hb hV' f X hn fun β hβ => (ht β hβ).elim fun a h => ⟨_, h⟩
  refine ⟨S', ⟨V', sp, par⟩, hM, fun w => ?_, fun β hβ => (ht β hβ).elim fun a h => ⟨a, h.2⟩⟩
  rw [← hw w]
  exact Set.ext_iff.1 hrange w

theorem joint_conclusions_of_parameter_estimates (s : GaussValuationAndBasisSteps) (hC : FunctionFieldInputs) (hA : NormMeanDegreeAxioms) : ImportedModelsCofinite ∧ TransitivityStatement ∧ GaussPointProperties := by
  have hFieldData2 := s.baseInput7
  have hGeometricData := s.localInput6
  have hFieldAux13 := s.globalInput3 hFieldData2
  have hValuationInput7 := s.comparisonInput7 hFieldData2
  have hFieldData := s.reductionInput3
  have hFieldExtra := s.auxiliaryInput5
  have hTensorData := s.fieldData4 hFieldData2 hFieldAux13 hFieldExtra
  have hFieldStep := s.ringData hFieldData2
  have hValuationApprox := s.chartData7 hFieldData hFieldExtra hFieldStep
  have hApproximationData := s.schemeInput hValuationInput7 hFieldData hTensorData hValuationApprox
  have hSchemeReduction := s.hSchemeData hC hFieldData2 hGeometricData hFieldAux13
  have hPathAux3 := s.baseConditions hFieldStep
  have hPathData := s.localConditions hPathAux3
  have hApproximationAux := s.globalConditions hA hFieldData hFieldExtra hValuationApprox hPathData
  have hTensorApprox2 := s.comparisonData6 hTensorData hApproximationAux
  have hApproximationReduction := s.reductionData2 hA hFieldData2 hFieldAux13 hTensorApprox2
  have hTensorAux3 := s.auxiliaryData5 hFieldAux13 hTensorApprox2 hTensorData
  have hDerivationInput2 := s.mapData hFieldAux13 hTensorAux3 hTensorData
  have hFieldComparison := s.pointData6 hFieldData2 hFieldAux13
  have hTensorStep := s.familyData3 hFieldAux13 hTensorData hFieldStep hApproximationData hTensorApprox2 hDerivationInput2 hFieldComparison
  have hGeomAux := s.parameterData2 hC hGeometricData hTensorStep
  have hDerivationData := s.degreeData hC hGeometricData hFieldAux13 hTensorData hFieldStep hApproximationData hApproximationReduction hGeomAux
  have hArithmeticInput3 := s.coefficientData hA
  have hCoreData := s.evaluationData2 hC hFieldData2 hGeometricData hTensorData
  have hBoundedDerivations := s.relationData2 hA hDerivationData hCoreData
  have hCoreAux3 := s.normalizationData hC hFieldData2 hGeometricData hFieldAux13 hTensorAux3
  have hCoreReduction := s.boundData2 hC hFieldData2 hCoreData hCoreAux3
  have hCoreEstimates := s.estimateData2 hC hFieldData2 hGeometricData hCoreData hCoreReduction
  have hScalingInput := s.scaleInput2
  have hScalingAux := s.scalingData hScalingInput
  have hScaledConstruction := s.hScaledData2 hC hFieldData2 hGeometricData hFieldAux13 hFieldStep hTensorApprox2 hCoreData
  have hScaledEstimates := s.geometryInput hFieldData2 hFieldAux13 hCoreData hScalingAux hScaledConstruction
  have hAffineInput := s.curveData2 hC
  have hAffineAux := s.planeData hFieldData2
  have hCoreAux := s.coordinateData4 hC hFieldData2 hGeometricData hCoreData hScaledEstimates hAffineInput hAffineAux
  have hAffineAux2 := s.polynomialData hC hGeometricData hCoreData hCoreAux
  have hOrthogonalInput := s.heightData2 hCoreEstimates
  have hCoreStep := s.first4 hC hFieldData2 hFieldAux13 hCoreData hCoreEstimates hCoreAux hAffineAux
  have hGeomStep := s.boxData3 hC hGeometricData hCoreEstimates hCoreStep
  have hOrthogonalAux := s.boxBounds hC hGeometricData hCoreData hCoreEstimates
  have hCoreBound := s.planePointInput hC hGeometricData hCoreData hCoreEstimates
  have hOrthogonalEstimates := s.planePointsInBox hC hCoreData hCoreEstimates hCoreAux hOrthogonalInput hGeomStep hCoreBound
  have hOrthogonalReduction := s.planePointEstimate hC hFieldData2 hFieldAux13 hFieldStep hCoreData hCoreEstimates hOrthogonalEstimates
  have hDegreeAux15 := s.curveEstimate2 hCoreData
  have hDegreeInput7 := s.heightEstimate2 hC
  have hDegreeEstimates := s.degreeEstimate hC hGeometricData hApproximationReduction hCoreData hCoreEstimates hAffineAux2 hDegreeAux15 hDegreeInput7
  have hCountingData := s.coefficientEstimate hC hCoreData hCoreEstimates hDegreeEstimates
  have hCoreReduce := s.evaluationEstimate hC hCoreData hCoreEstimates hCountingData
  have hCountingEstimates := s.localData16 hC hCoreData hCoreEstimates hCoreReduce
  have hCombinedEstimates := s.placeData6 hC hCoreData hCoreEstimates hOrthogonalReduction hCountingData hCoreReduce hCountingEstimates
  have hComparisonInput6 := s.valuationData5 hC
  have hComparisonAux7 := s.orderData hC hCoreData hComparisonInput6
  have hComparisonBase := s.localBounds hC hCoreData
  have hComparison34 := s.placeBounds2 hC hCoreData hComparisonAux7 hComparisonBase
  have hOrthogonalConsequence := s.valuationBounds2 hOrthogonalAux
  have hOrthogonalCount := s.orderBounds hGeometricData hCoreEstimates hGeomStep hCountingEstimates
  have hFinalStep := s.second2 hC hCoreEstimates hGeomStep hOrthogonalAux hCountingData hCombinedEstimates hOrthogonalConsequence hOrthogonalCount
  have hDerivationReduction := s.radicalInput hC hGeometricData hTensorStep hCoreData hBoundedDerivations hCountingData hComparison34 hFinalStep
  have hSchemeInput2 := s.localScaleData
  have hSchemeBase := s.localScaleInput hFieldData2 hGeometricData hFieldAux13
  have hGeometryAux := s.scaleConditions hGeometricData
  have hConstantInput := s.scaleBounds3 hC
  have hConstantAux := s.localScaleEstimate hC hCoreData
  have hSchemeConclusion := s.radicalEstimate hC hGeometricData hFieldAux13 hApproximationData hSchemeReduction hCoreData hSchemeInput2 hSchemeBase
    hGeometryAux hConstantInput hConstantAux
  have hCoreLink := s.orderEstimate hC hCoreData hCoreEstimates
  have hTransferData := s.radicalOrderData hC hGeometricData hCoreData hCoreEstimates hCoreLink
  have hConstructionInput := s.radicalOrderInput hC
  have hConstructionAux2 := s.localScaleReduction hC hCoreData hCoreEstimates hOrthogonalReduction hConstructionInput
  have hTransferConstruction := s.radicalOrderBoundOfLocalScale hC hCoreData hCoreEstimates hOrthogonalReduction hTransferData hConstructionInput hConstructionAux2
  have hOrthogonalConstruction := s.radicalOrderEstimate hC hCoreEstimates hGeomStep hConstructionInput
  have hDegreeConstruction := s.localComparison hCoreEstimates hDegreeEstimates
  have hCombinedConstruction := s.globalComparison hCoreEstimates hTransferConstruction hOrthogonalConstruction hDegreeConstruction
  have hConstructionReduction := s.combinedBounds hCoreEstimates hCombinedConstruction
  have hCombinedReduction := gaussian_ray_model_exists hDerivationReduction hSchemeConclusion hConstructionReduction
  have hReductionAux6 := s.finalReduction2 hC hCoreData
  have hConstructionData := s.setupInput hC hConstructionInput
  have hAuxData := s.hSetup9
  have hArithmeticData3 := s.initialData8 hA hGeometricData hArithmeticInput3
  have hArithmeticAux3 := s.intermediateData2 hC hA hFieldData2 hFieldAux13 hArithmeticInput3
  have hArithmeticBase := s.compatibilityData hA hArithmeticInput3
  have hArithmeticEstimates := s.conclusionInput hC hA hFieldData2 hFieldAux13 hApproximationData hTensorAux3 hArithmeticInput3 hConstructionInput hArithmeticAux3
    hArithmeticBase
  have hFinalReduction := s.conclusionData hA hArithmeticInput3 hCombinedReduction hReductionAux6 hConstructionData hArithmeticData3 hArithmeticEstimates
  refine ⟨fun L Ω F _ _ _ _ _ _ t ht _ C => ⟨fun b => ?_, hFinalReduction L Ω F t ht C⟩,
    fun L Ω F _ _ _ _ _ _ t ht _ X b S M hM => hReductionAux6 L Ω F b.1 (hArithmeticInput3 L Ω t ht b) X S M hM,
    fun L Ω F _ _ _ _ _ _ t ht b w z hw => ?_⟩
  · obtain ⟨B, hB, hr, hγ⟩ := hConstructionData L Ω F t ht C
    obtain ⟨S, M, hM, hw, -⟩ := hCombinedReduction L Ω F b.1 (hArithmeticInput3 L Ω t ht b) C.X B hB hr
    exact ⟨S, M, hM, hAuxData L Ω F t ht C b B S M hγ hw⟩
  · have hb := hArithmeticInput3 L Ω t ht b
    have hfin := (hC.poleDegree Ω F z ((hGeometricData L Ω F b.1 hb w z).2 hw).2.2.1).1
    refine ⟨((hTensorData L Ω F b.1 hb w z hw).2.2 inferInstance).2, fun a => hTensorStep L Ω F b.1 hb w z a hw hfin,
      hDerivationData L Ω F b.1 hb w z hw, ?_⟩
    obtain ⟨S, V, e, hV, he⟩ := hSchemeReduction L Ω F b.1 hb Unit (fun _ => w) (fun _ => z)
      (fun _ _ _ => rfl) fun _ => hw
    exact ⟨S, V, hV, he⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

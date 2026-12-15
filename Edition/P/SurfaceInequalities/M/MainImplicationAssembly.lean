/- Reading edition
Combines all intermediate implication steps of the proof plan to derive the arithmetic
subgroup conclusion together with the relative auxiliary frame existence from the basic
input hypotheses.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open ValuedFunctionFields

theorem arithmetic_and_relative_frame_existence (h1 : GaussNormLagrangeStep) (h2 : LocalAlgebraOfValuationPowerRelation) (h3 : WeightedNormLowerStep) (h4 : WeightedNormUpperStep) (h5 : PointBoundsOfLocalAlgebra) (hScaledHeight4 : PointEnumerationStep)
    (h7 : MatchedGeneratedOfJetIndex) (hLeadingSpace : LocalEstimateOfPointBounds) (hDeltaThreshold : DeltaThresholdReduction) (hLogRatio3 : LogRatioDefinabilityStep) (hThresholdStep : ThresholdDefinabilityStep) (h12 : DerivationDependenceOfJetIndex)
    (h13 : DerivationExistenceStep) (hVolumeAxioms : FirstMomentFormulaOfBranchNormAgreement) (hGeometricPointStep : GeometricPointStep) (hSpecializationStep : AdmissibleSpecializationStep2) (hTripleIndexStep : GlobalLowerBoundOfLocalEstimates) (hProductFormula2 : ProductFormulaStep) (hSerreStep : CoordinateHeightBoundOfPlaceSums)
    (hPointDistance : PointDistanceStep) (h21 : EvaluationSupStep) (hRegularDescent : RecursiveStepOfBranchEstimates) (h23 : BaseVolumeBoundStep) (hGlobalVolume : GlobalVolumeStep) (hApproxSubspace : AdmissibleFrameConstruction) (hMomentFunctional : MomentFunctionalStep)
    (hGermUniqueness : ComponentGermUniquenessReduction) (hVanishingMoments : VanishingMomentsStep) (hSmallVector : NormalizedFrameOfInterpolation) (hChartBaseChange : FrameTransferOfBoxEstimates) (h31 : NormalizedFrameDescentOfInterpolation) (h32 : IndependentSectionsOfFrameTransfer)
    (hUniformBound24 : ControlledApproxOfFrameTransfer) (hArchimedean : UniformFrameOfControlledApprox) (hFewOptimal : AuxiliaryFrameDataConstruction) (hFunctionFieldIso : FieldOfDefinitionOfMatchedGenerated) (hLiftTransport : AuxiliaryHeightBoundOfFrameData) (hRelativeVolume : RelativeFrameOfMinorAndHeightBounds)
    (hArithmeticStep : ArithmeticSubgroupStep) :
    GaloisBasis → DimensionFormula2 → Val.BoxEstimates → TangentFrame.PlaceProperties → HasDefinableGraph.BoxEstimates → HasBoundedFibers.BoxEstimates → LocalData → DifferentialFormCriterion → UniformAuxiliaryEstimates ∧ RelativeAuxiliaryFrameExistence := fun k n v p t s l f =>
  have hPolyInput : PolynomialBoundOfGridValues := h1 v.poly
  have hRegular13 : LocalAlgebraProperties := h2 k.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have hRegularAux : WeightedNormPointBound := h3 k.saturated_of_lift_base v hRegular13
  have hPolyRegular : WeightedNormFromPoints := h4 k.saturated_of_lift_base v v.growth6 hPolyInput hRegular13
  have points' : PointBounds2 := h5 k.saturated_of_lift_base v.init3 hRegular13 hRegularAux hPolyRegular
  have hPointEnumeration : ExistsEnumerationOfPlaces := hScaledHeight4 k.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have hImportedJump : MatchedGenerated := h7 t.augmentedJacobian4 points'
  have hPointBound6 : LeadingSpaceDescription := hLeadingSpace k.saturated_of_lift_base t hRegular13 points'
  have hPointGrowth : DeltaThresholdCharacterization := hDeltaThreshold l.1 t points' hPointBound6
  have hTInput : LogRatioDefinability2 := hLogRatio3 t
  have hTAux10 : ThresholdDefinability := hThresholdStep t hTInput
  have hJump : DerivationDependence := h12 t.augmentedJacobian4
  have hBaseInput6 : DerivationKillingSubfield := h13 k.saturated_of_lift_base
  have volume' : WeightedMinorFirstMomentFormula := hVolumeAxioms k.degreeSub l.2.1 t points'
  have hVolume : AuxiliaryFirstMomentNonneg := hGeometricPointStep k n l.1 l.2.2.1 f hPointGrowth hJump hBaseInput6 volume'
  have hSInput : AdmissibleSpecialization2 := hSpecializationStep s
  have inner' : EventualGlobalHeightLowerBound := hTripleIndexStep t s hTAux10 hJump hVolume hSInput
  have hPrimeInput2 : ProductFormulaAxioms := hProductFormula2 v.init3 p
  have hSerreUniformity2 : HeightBoundOfCoordinateBounds := hSerreStep p hPrimeInput2
  have hPrimeAux11 : InverseBranchDistanceHeightBound := hPointDistance p hPrimeInput2
  have hLevelInput3 : EvaluationSupFormula := h21 k.saturated_of_lift_base v.exists_order_set_card_eq_finrank t.augmentedJacobian4
  have level' : FiniteIntermediateField := hRegularDescent t s hPointEnumeration hTAux10 hLevelInput3
  have hLevelBound8 : LatticeEstimates := h23 p t.augmentedJacobian4 points' hPointEnumeration hPrimeInput2 hPrimeAux11 hLevelInput3 level'
  have upper' : GlobalVolumeInequality := hGlobalVolume t.augmentedJacobian4 points' hImportedJump hPointGrowth hPrimeInput2 hLevelInput3
  have hBaseBound6 : ExistsAdmissibleFrameOfGenerators := hApproxSubspace k.saturated_of_lift_base k.compat11
  have hRegularBound2 : MomentFunctionalExists := hMomentFunctional k.saturated_of_lift_base v.exists_order_set_card_eq_finrank hRegular13
  have hSaturated : ComponentGermUniqueness := hGermUniqueness k.saturated_of_lift_base v v.growth6 hRegular13
  have hDerivedBound3 : SectionInterpolationByMoments := hVanishingMoments t.augmentedJacobian4 hRegularBound2 hSaturated
  have first' : ExistsNormalizedAdmissibleFrame := hSmallVector s hBaseBound6 hDerivedBound3
  have down' : EventuallyNormalizedFrameData := hChartBaseChange s
  have up' : NormalizedFrameDescent := h31 k.saturated_of_lift_base s hDerivedBound3
  have hDown : IsGaloisEquivariantNormFamily := h32 s hDerivedBound3 down'
  have close' : EventuallyControlledFrameApproximation := hUniformBound24 t s points' hPointEnumeration hTAux10 down'
  have start' : UniformArithmeticFrameExistence := hArchimedean p t s first' down' hDown close'
  have hCoeffBound14 : ExistsAuxiliaryFrameData := hFewOptimal s hPointEnumeration hImportedJump
  have hPoints : FiniteFieldOfDefinitionForAuxiliaryData := hFunctionFieldIso l.1 s points' hPointEnumeration hImportedJump
  have hTripleBound2 : UniformParameterBound := hLiftTransport p s hJump hSInput inner' hSerreUniformity2 upper' up' hCoeffBound14 hPoints
  have second' : RelativeAuxiliaryFrameExistence2 := hRelativeVolume l.2.2.2 level' start' hTripleBound2
  have hArithmeticSubgroup : UniformAuxiliaryEstimates := hArithmeticStep p hLevelBound8 second'
  ⟨hArithmeticSubgroup, second'⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

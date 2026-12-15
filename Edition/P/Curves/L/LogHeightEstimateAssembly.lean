/- Reading edition
Packages the counting prerequisites and combines conditional algebraicity, point height,
local scale, and height comparison estimates to derive the logarithmic height conclusion.
-/

import P.Curves.P.PointedFamilyHeightCriteria

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open WeightedCopyFamily

structure CopyFamilyHypotheses : Prop extends BaseIngredients where
  copyData2 : WeightedCopyFamily.JacobianDerivationExists
  copyWeights : WeightedCopyFamily.JacobianDerivationUniqueUpToScalar
  copyRelations : WeightedCopyFamily.JacobianDerivationStableUnderSnoc
  copyBounds : WeightedCopyFamily.JacobianDerivationPermutationSign
  linearData : JacobianDerivationExistenceAndSpan
  rowSelection2 : WeightedCopyFamily.BoundedLinearSystemSolution
  linearSolution : WeightedCopyFamily.IndependentDerivationsAtDualisingZero
  tangent5 : WeightedCopyFamily.DerivationDependence
  tangentCoordinates : WeightedCopyFamily.SmoothLocusOfJacobianDerivation
  planeCurveChart : WeightedCopyFamily.StandardSmoothDualisingDerivation
  localGenerators2 : WeightedCopyFamily.JacobianIdealSelfGenerated
  nodeIdentities : NodeIdentities2
  nodeCoordinates : WeightedCopyFamily.QuasiFiniteFiberDegreeBound
  coordinateOrder : WeightedCopyFamily.JacobianFiberDegreeBound
  coordinateBounds : WeightedCopyFamily.StandardSmoothCurveLocalDomain
  extensionData2 : WeightedCopyFamily.UltraproductExistsAndFunctorial
  growthTransfer : WeightedCopyFamily.UltraproductPolynomialTransfer
  extensionBounds : WeightedCopyFamily.UltraproductIntermediateFieldTransfer
  transcendence2 : WeightedCopyFamily.UltraproductTranscendenceTransfer
  generatorRelations : WeightedCopyFamily.AlgebraicElementsInCompositum
  tupleEstimate : WeightedCopyFamily.UltraproductAlgebraicInCompositum
  vectorProperties : WeightedCopyFamily.PlanePresentationTranscendence
  minimalVectorConjugates : WeightedCopyFamily.TwoElementRelation
  matrixEstimate : WeightedCopyFamily.UltraproductGeneratorsTransfer
  vectorRelation : WeightedCopyFamily.InfiniteTranscendentalConjugates
  quadraticEllipseEmbedding : WeightedCopyFamily.TranscendentalEmbeddingExtension
  embeddingBounds : WeightedCopyFamily.DirectionalRigidity
  clearDenominators6 : WeightedCopyFamily.CommonDenominatorBound2
  implicitPolynomial : WeightedCopyFamily.PolynomialRootHeightBound5
  implicitDerivativeHeightBound : WeightedCopyFamily.SpecializedRootHeightBound2
  heightComparison2 : WeightedCopyFamily.SpecializationHeightBound5
  weightProperties : WeightedCopyFamily.StandardGradedFiltrationsExist
  uniformBound3 : WeightedCopyFamily.UltraproductValuationRingOfFiltrations
  localEstimates : WeightedCopyFamily.GradedFiltrationLinearBounds
  weightEstimates2 : WeightedCopyFamily.EmbeddingFiberIntegralBound
  growthEstimate : WeightedCopyFamily.InverseSquareDiskIntegralBound
  productBound3 : WeightedCopyFamily.EmbeddingMassProductBound
  sumBound2 : WeightedCopyFamily.LocalLogarithmicFormCriterion
  comparison9 : WeightedCopyFamily.FrameHeightBounds
  localEquation : WeightedCopyFamily.LocalRingProperties
  residueLift4 : WeightedCopyFamily.SectionEvaluationProperties
  placeResidueProperties : WeightedCopyFamily.PointEvaluationProperties
  linearRelation : ProjectiveEvaluationCriterion
  coefficientChoice : WeightedCopyFamily.UltrafilterPointExistence
  transformedCoefficientSizeTransfer : WeightedCopyFamily.ValuationSpecializationProperties
  coefficientBounds : WeightedCopyFamily.UniformProperCoverBounds
  familyEstimate : WeightedCopyFamily.RegularOnInfPullbackDecomposition
  uniformFamilyBound : WeightedCopyFamily.UniformFiberCoverBounds
  functionExtension : WeightedCopyFamily.RestrictionProperty
  curvePointPair : WeightedCopyFamily.CurvePointEvaluationProperties
  pointProperties : WeightedCopyFamily.AffineRegularFunctionsDedekind
  parameterData3 : WeightedCopyFamily.ParameterDifferentialProperties
  parameterBounds2 : WeightedCopyFamily.SmoothConnectedGeometricallyIntegral
  parameterTransfer : WeightedCopyFamily.PlanePresentationBaseChange
  scaleSpec : WeightedCopyFamily.InfiniteDepthScaling
  familyGrowth : WeightedCopyFamily.HeightBoundOfSectionData
  familyComparison : WeightedCopyFamily.PositiveGenusCanonicalSemiample
  familyProduct : WeightedCopyFamily.CanonicalChartExistence
  almostSuperadditive : WeightedCopyFamily.NodalLocalWeightProperties
  smoothChartProperties : WeightedCopyFamily.SmoothLocusProperties
  atlas2 : WeightedCopyFamily.FiniteChartCover
  chartCoordinates2 : WeightedCopyFamily.AffineFiberEvaluationProperties
  pointRepresentation : WeightedCopyFamily.SmoothFiberLocusMembership
  pointwiseBoundedRepresentation2 : WeightedCopyFamily.ExistsFormOnSmoothFibers
  representationData : WeightedCopyFamily.LocalDifferentialGeneration
  pointParameters : WeightedCopyFamily.FiberSectionSpecialization
  pointBounds3 : WeightedCopyFamily.SmoothRestrictionOfSmoothFibers
  pointRealization : WeightedCopyFamily.SmoothFiberExistence
  polynomialData2 : WeightedCopyFamily.FiberFunctionFieldUniqueness
  restrictionBounds : WeightedCopyFamily.ChartRigidityOfFiniteModuli
  restrictedPolynomial : WeightedCopyFamily.RelativeSemiampleFiniteCover
  regularCover2 : WeightedCopyFamily.LocalPresentationRatioRegularity
  localIndexBound : WeightedCopyFamily.PresentationImageScaling
  localComparison2 : WeightedCopyFamily.UniformChartScaleBounds
  globalComparison2 : WeightedCopyFamily.UniformSectionDataOfFiniteModuli
  heightInput4 : PositiveGenusFamilyRealization
  finalEstimate2 : FamilyHeightOfCanonicalAndPlaneBounds

theorem copy_family_assembly (s : WeightedCopyFamily.AuxiliaryParameterEstimates) (b : BaseIngredients) : CopyFamilyHypotheses :=
  have hCopyData := s.base_change2 b
  have hCopyWeights := s.reduction_good b
  have hCopyRelations := s.kernel_finite b
  have hCopyAux := s.torsion_injective b
  have hCopyLinear := s.tangent_space b hCopyData hCopyWeights hCopyRelations hCopyAux
  have hLinearData := s.formal_group b
  have rank' := s.torsion_bound b
  have hData := s.tangent_torsion b
  have hRank := s.height_lower b
  have hRankAux := s.height_upper b hCopyData
  have hRankSpec := s.canonical_height b
  have hRankBound := s.descent_map b hCopyData
  have hFinalAux := s.selmer_bound b
  have hCombined := s.rank_bound b hLinearData hFinalAux
  have hBaseInput := s.lattice_covolume b
  have hLatticeMinimum := s.lattice_minimum b
  have hGapPrinciple := s.gap_principle b
  have hRepulsion := s.repulsion b
  have hLargePointsGap := s.large_points_gap b
  have hSmallPoints := s.small_points b
  have hCountingLarge := s.counting_large b hRepulsion hLargePointsGap hSmallPoints
  have hCountingSmall := s.counting_small b
  have relation' := s.sphere_packing b
  have hCombinedCount := s.cone_bound b hGapPrinciple hLargePointsGap hCountingLarge hCountingSmall relation'
  have hPreEmbedding := s.angle_bound b
  have embed' := s.total_count b
  have hEmbeddingBound := s.final_bound b hCountingSmall hPreEmbedding embed'
  have hClearDenominators := s.clearS b
  have hCoeffHeight := s.coeff_height_bound b
  have hRootHeight := s.root_height_le_log b hCoeffHeight
  have hDiscriminantBound := s.discriminant_bound b hLatticeMinimum hGapPrinciple hCombinedCount hEmbeddingBound hClearDenominators hRootHeight
  have hPreNormData := s.resultant_bound b
  have hNormBound := s.norm_bound b
  have hLiouvilleBound := s.liouville_bound b
  have hSiegelLemma := s.siegel_lemma b
  have hAuxPolynomial := s.aux_polynomial b
  have hVanishingOrder := s.vanishing_order b hSiegelLemma hAuxPolynomial
  have hZeroEstimate := s.zero_estimate b
  have compare' := s.extrapolation2 b
  have hPreBoxData := s.interpolation2 b
  have hBoxEstimate := s.box_estimate2 b
  have hPointEvalFiber := s.point_evaluation_fiber b hPreBoxData
  have hFiber := s.fiber_count b hPreBoxData hPointEvalFiber
  have hCoefficientChoice := s.specialization3 b hPreBoxData hPointEvalFiber hBoxEstimate
  have hCoefficientBound := s.transformed_size b hPreBoxData hPointEvalFiber hBoxEstimate
  have hCoefficientEstimate := s.size_monotone b hPreBoxData hLatticeMinimum hNormBound hCoefficientChoice hCoefficientBound
  have product' := s.cube_input b hPreBoxData
  have hProductEstimate := s.grid_bound b hPreBoxData hPointEvalFiber hBoxEstimate hLiouvilleBound hCoefficientEstimate product'
  have restrict' := s.column_bound b hPreBoxData hPointEvalFiber
  have hLocalData := s.gram_det b hPreBoxData hPointEvalFiber
  have hBaseData := s.nondegenerate_pair b
  have hScaleData := s.isometry_mod_four b
  have hComparisonInput := s.lp_isometry b hBaseInput
  have hInitialBound := s.hermitian_pairing b
  have hUniformComparison := s.theta_transport b hLocalData
  have hScaleComparison := s.unipotent_preserves b hPreNormData hVanishingOrder hZeroEstimate compare' hScaleData hUniformComparison
  have hPreChartData := s.coset_reduction b
  have hChartEmbedding := s.frame_solution b hRankAux hPreBoxData
  have hChartData := s.valuation_ring b hPreBoxData
  have hChartCover := s.open_chart b hPreBoxData hChartData
  have atlas' := s.noetherian2 b hRankSpec hChartCover
  have hRestrictionBound := s.sign_condition b hPreBoxData hPointEvalFiber hBoxEstimate restrict' hLocalData
  have hRankEstimate := s.weight_simplex b rank' hData hPreBoxData hPointEvalFiber restrict' hBaseData hChartCover
    hRestrictionBound
  have hChartRestriction2 := s.cut_weight b hLinearData hPreBoxData hPointEvalFiber restrict' hChartData hChartCover hRestrictionBound
    hRankEstimate
  have hUniformRestriction := s.block_compat b hPreBoxData hPointEvalFiber restrict' hLocalData hChartData hRestrictionBound hRankEstimate
  have hScaledRestriction := s.exceptional_bound b hPreBoxData hPointEvalFiber restrict' hLocalData hScaleData hChartData
    hChartRestriction2 hUniformRestriction
  have hChartInput := s.graded_family b hRank hChartCover
  have hChartComparison := s.trailing_coeff b hComparisonInput hChartCover hChartInput
  have hRestrictionEstimate := s.descent_step b hBoxEstimate restrict' hBaseData hRestrictionBound
  have hChartTransfer := s.descent_base b hBoxEstimate hChartComparison hRestrictionEstimate
  have hLocalFormula := s.first_counting_condition2 b hPreBoxData
  have hLocalBound := s.second_counting_condition2 b hPreBoxData
  have hResidueBound := s.counting_total b hPreBoxData hPointEvalFiber
  have hHeightTransfer := s.tail_bound b hCombined hDiscriminantBound hLiouvilleBound hPointEvalFiber hBoxEstimate hChartData hRestrictionBound
    hRankEstimate hChartTransfer
  have hAtlasEstimate := s.growth_bound2 b hPreBoxData hPointEvalFiber hProductEstimate restrict' hLocalData hChartData atlas'
    hScaledRestriction hLocalFormula hLocalBound hResidueBound hHeightTransfer
  have hAtlasBound := s.closing_bound b hPreChartData hChartEmbedding hChartData hLocalFormula
  have hFinalComparison := s.main_theorem2 b hInitialBound hScaleComparison hAtlasEstimate
  ⟨b, hCopyData, hCopyWeights, hCopyRelations, hCopyAux, hCopyLinear, hLinearData, rank', hData, hRank,
    hRankAux, hRankSpec, hRankBound, hFinalAux, hCombined, hBaseInput, hLatticeMinimum, hGapPrinciple,
    hRepulsion, hLargePointsGap, hSmallPoints, hCountingLarge, hCountingSmall, relation', hCombinedCount, hPreEmbedding,
    embed', hEmbeddingBound, hClearDenominators, hCoeffHeight, hRootHeight, hDiscriminantBound, hPreNormData, hNormBound, hLiouvilleBound, hSiegelLemma,
    hAuxPolynomial, hVanishingOrder, hZeroEstimate, compare', hPreBoxData, hBoxEstimate, hPointEvalFiber, hFiber, hCoefficientChoice,
    hCoefficientBound, hCoefficientEstimate, product', hProductEstimate, restrict', hLocalData, hBaseData, hScaleData,
    hComparisonInput, hInitialBound, hUniformComparison, hScaleComparison, hPreChartData, hChartEmbedding, hChartData, hChartCover,
    atlas', hRestrictionBound, hRankEstimate, hChartRestriction2, hUniformRestriction, hScaledRestriction, hChartInput, hChartComparison, hRestrictionEstimate,
    hChartTransfer, hLocalFormula, hLocalBound, hResidueBound, hHeightTransfer, hAtlasEstimate, hAtlasBound, hFinalComparison⟩

def UltraproductExistenceInput : Prop := CopyFamilyHypotheses → UltraproductPointExistence
def UltraproductEqualityInput : Prop := CopyFamilyHypotheses → UltraproductPointEventualEquality
def UltraproductBaseInput : Prop := CopyFamilyHypotheses → UltraproductBaseCompatibility
def PointDescentInput : Prop := CopyFamilyHypotheses → SpecEpiLifting
def ChartEvaluationInput : Prop := CopyFamilyHypotheses → ChartEvaluationAndGeneration
def MarkedUltraproductFromPointLaws : Prop := CopyFamilyHypotheses → UltraproductPointExistence → UltraproductPointEventualEquality → UltraproductBaseCompatibility → SpecEpiLifting → ChartEvaluationAndGeneration → MarkedSystemUltraproductExistence
def SystemBaseChangeFromDescent : Prop := CopyFamilyHypotheses → SpecEpiLifting → PointedSystemBaseChange
def UniversalSolutionRealizationInput : Prop := CopyFamilyHypotheses → UniversalSolutionRealization
def SmoothFiberSpecializationInput : Prop := CopyFamilyHypotheses → SmoothFiberSpecializationLaws
def FunctionFieldIsomorphismInput : Prop := CopyFamilyHypotheses → FieldIsoExtends
def PointFinitenessFromFiberLaws : Prop := CopyFamilyHypotheses → UniversalSolutionRealization → SmoothFiberSpecializationLaws → FieldIsoExtends → FixedValuationPointFiniteness
def TranscendentalOrbitInput : Prop := CopyFamilyHypotheses → InfiniteTranscendentalOrbit
def PlaneAutomorphismsFromOrbit : Prop := CopyFamilyHypotheses → InfiniteTranscendentalOrbit → InfiniteConjugates
def ClosedFieldAlgebraicityFromOrbits : Prop := CopyFamilyHypotheses → PointedSystemBaseChange → FixedValuationPointFiniteness → InfiniteConjugates → ClosedFieldPointAlgebraicity
def AlgebraicityFromClosedField : Prop := CopyFamilyHypotheses → PointedSystemBaseChange → ClosedFieldPointAlgebraicity → PointAlgebraicity
def BasicHeightFromUltraproduct : Prop := CopyFamilyHypotheses → MarkedSystemUltraproductExistence → PointAlgebraicity → BasicOpenPointHeightBound
def GlobalHeightFromBasicOpens : Prop := CopyFamilyHypotheses → BasicOpenPointHeightBound → GlobalPointHeightBound
def AssemblyImplication : Prop := CopyFamilyHypotheses → PointedSystemBaseChange → SmoothFiberSpecializationLaws → GlobalPointHeightBound → CurveReductionHeightExists
def UnramifiedDerivativeInput : Prop := CopyFamilyHypotheses → DerivationNonvanishing
def MarkedTransitionInput : Prop := CopyFamilyHypotheses → MarkedDivisorTransitionLaws
def DerivativeUnitFromUnramified : Prop := CopyFamilyHypotheses → DerivationNonvanishing → MarkedDivisorTransitionLaws → MarkedGeneratorDerivativeUnit
def AffineCoverFromDerivativeUnits : Prop := CopyFamilyHypotheses → MarkedDivisorTransitionLaws → MarkedGeneratorDerivativeUnit → AffineUnitCover
def CompactPowerClearingInput : Prop := CopyFamilyHypotheses → CompactPowerClearing
def AmpleCoverFromPowerClearing : Prop := CopyFamilyHypotheses → CompactPowerClearing → AmpleSectionCover
def EmbeddingMassBoundInput : Prop := CopyFamilyHypotheses → EmbeddingMassProductBound2
def PlaceSumBoundInput : Prop := CopyFamilyHypotheses → PlaceSumDenominatorBound
def HeightDifferenceFromPlaceBounds : Prop := CopyFamilyHypotheses → EmbeddingMassProductBound2 → PlaceSumDenominatorBound → HeightDifferenceBound2
def RegularChartScaleInput : Prop := CopyFamilyHypotheses → RegularChartScaleBound
def DerivativeUnitScaleInput : Prop := CopyFamilyHypotheses → DerivativeUnitScaleBound
def ScaleCoverFromChartBounds : Prop := CopyFamilyHypotheses → MarkedDivisorTransitionLaws → AffineUnitCover → RegularChartScaleBound → DerivativeUnitScaleBound → coverExistence
def ComparisonDataFromPointHeight : Prop := CopyFamilyHypotheses → CurveReductionHeightExists → MarkedDivisorTransitionLaws → AmpleSectionCover → coverExistence → MarkedHeightComparisonDataExistence
def LogHeightFromComparisonData : Prop := CopyFamilyHypotheses → HeightDifferenceBound2 → MarkedHeightComparisonDataExistence → LogHeightOfCanonicalAndModels

structure AuxiliaryParameterEstimates : Prop where
  baseInput2 : UltraproductExistenceInput
  supportInput : UltraproductEqualityInput
  frameInput2 : UltraproductBaseInput
  reductions : PointDescentInput
  valuationInput3 : ChartEvaluationInput
  periodInput : MarkedUltraproductFromPointLaws
  coordinateInput : SystemBaseChangeFromDescent
  localInput2 : UniversalSolutionRealizationInput
  growthInput : SmoothFiberSpecializationInput
  boundInput2 : FunctionFieldIsomorphismInput
  degreeInput : PointFinitenessFromFiberLaws
  restrictionInput2 : TranscendentalOrbitInput
  uniformityInput : PlaneAutomorphismsFromOrbit
  actionData : ClosedFieldAlgebraicityFromOrbits
  actionMap : AlgebraicityFromClosedField
  actionOrbit : BasicHeightFromUltraproduct
  orbitDimension : GlobalHeightFromBasicOpens
  infinitesimalAction : AssemblyImplication
  infinitesimalActionMinor : UnramifiedDerivativeInput
  minorData : MarkedTransitionInput
  minorRank : DerivativeUnitFromUnramified
  rankCondition : AffineCoverFromDerivativeUnits
  tangentData : CompactPowerClearingInput
  tangentMap : AmpleCoverFromPowerClearing
  tangentRank : EmbeddingMassBoundInput
  orbitMap : PlaceSumBoundInput
  orbitClosure : HeightDifferenceFromPlaceBounds
  stabilizerData : RegularChartScaleInput
  stabilizerRank : DerivativeUnitScaleInput
  dimensionBound : ScaleCoverFromChartBounds
  actionBound : ComparisonDataFromPointHeight
  actionConclusion : LogHeightFromComparisonData

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (b : CopyFamilyHypotheses) : LogHeightOfCanonicalAndModels :=
  have hBaseInput10 := s.baseInput2 b
  have hSupportInput := s.supportInput b
  have hFrameInput5 := s.frameInput2 b
  have dualising_derivations_proportional := s.reductions b
  have hValuationInput6 := s.valuationInput3 b
  have hPeriodInput2 := s.periodInput b hBaseInput10 hSupportInput hFrameInput5 dualising_derivations_proportional hValuationInput6
  have hCoordinateInput2 := s.coordinateInput b dualising_derivations_proportional
  have hLocalInput8 := s.localInput2 b
  have hGrowthInput8 := s.growthInput b
  have hPreliminary := s.boundInput2 b
  have hDegreeInput5 := s.degreeInput b hLocalInput8 hGrowthInput8 hPreliminary
  have hRestrictionInput := s.restrictionInput2 b
  have hUniformityInput := s.uniformityInput b hRestrictionInput
  have hActionData3 := s.actionData b hCoordinateInput2 hDegreeInput5 hUniformityInput
  have hActionMap := s.actionMap b hCoordinateInput2 hActionData3
  have hActionOrbit := s.actionOrbit b hPeriodInput2 hActionMap
  have hOrbitDimension := s.orbitDimension b hActionOrbit
  have hInfinitesimalAction := s.infinitesimalAction b hCoordinateInput2 hGrowthInput8 hOrbitDimension
  have hActionMinor := s.infinitesimalActionMinor b
  have hMinorData := s.minorData b
  have hMinorRank := s.minorRank b hActionMinor hMinorData
  have refine' := s.rankCondition b hMinorData hMinorRank
  have hTangentData := s.tangentData b
  have hTangentMap := s.tangentMap b hTangentData
  have hTangentRank := s.tangentRank b
  have hOrbitMap := s.orbitMap b
  have hOrbitClosure := s.orbitClosure b hTangentRank hOrbitMap
  have hStabilizerData := s.stabilizerData b
  have hStabilizerRank := s.stabilizerRank b
  have hDimensionBound2 := s.dimensionBound b hMinorData refine' hStabilizerData hStabilizerRank
  have hActionBound := s.actionBound b hInfinitesimalAction hMinorData hTangentMap hDimensionBound2
  have hActionConclusion := s.actionConclusion b hOrbitClosure hActionBound
  hActionConclusion

end ArithmeticCore.SmoothCurveData.MainAssembly

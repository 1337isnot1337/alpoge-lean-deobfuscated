/- Reading edition
Defines the bundle of base ingredients and a chain of implication steps, each deriving a
geometric or arithmetic input from earlier ones, ending in explicit height bounds for
families.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly
import P.Curves.N.NodalFamiliesAndRelativeHeightBounds

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily

structure BaseIngredients : Prop extends ArithmeticPrerequisites, SectionHeightResults where
  exists_local_sheets_of_covering : ComplexParametrization
  basicInput : CurveMassEqEmbeddingMass
  powers : PluriformBasis
  chain : LocalCriterion
  local_parameter_exists : LocalPluriformParameterExistence
  pointAbove : ExpansionParameterAndValueCriteria
  baseChange7 : CurveFunctionFieldBaseChange
  heightEq2 : MilnorWood2.ArithmeticModel.HeightBaseChange2

theorem weighted_copy_family_properties (s : SectionHeightReductions) (b : ArithmeticPrerequisites) (h : MilnorWood2.ArithmeticModel.HeightBaseChange2) : BaseIngredients :=
  ⟨b, s.top b, s.beta3 b (s.alpha3 b), s.delta9 b, s.epsilon5 b, s.zeta5 b, s.iota b (s.epsilon5 b),
    s.mu4 b, s.omicron b, h⟩

def PresentationDerivationStep : Prop := BaseIngredients → JacobianDerivationExists
def DerivationUniquenessStep : Prop := BaseIngredients → JacobianDerivationUniqueUpToScalar
def DerivationSpanStep : Prop := BaseIngredients → JacobianDerivationStableUnderSnoc
def DerivationKernelStep : Prop := BaseIngredients → JacobianDerivationPermutationSign
def JacobianDerivationStep : Prop := BaseIngredients → JacobianDerivationExists → JacobianDerivationUniqueUpToScalar → JacobianDerivationStableUnderSnoc → JacobianDerivationPermutationSign → JacobianDerivationExistenceAndSpan
def DualisingDerivationIdentityOfGeometry : Prop := BaseIngredients → BoundedLinearSystemSolution
def CotangentStep : Prop := BaseIngredients → IndependentDerivationsAtDualisingZero
def TangentStep : Prop := BaseIngredients → DerivationDependence
def SmoothnessCriterionStep : Prop := BaseIngredients → SmoothLocusOfJacobianDerivation
def PlaneCurveChartStep : Prop := BaseIngredients → JacobianDerivationExists → StandardSmoothDualisingDerivation
def AtlasCoverStep : Prop := BaseIngredients → JacobianIdealSelfGenerated
def NodeIdentitiesStep : Prop := BaseIngredients → JacobianDerivationExists → NodeIdentities2
def DeterminantBoundStep2 : Prop := BaseIngredients → QuasiFiniteFiberDegreeBound
def CramerQuotientChainStep : Prop := BaseIngredients → BoundedLinearSystemSolution → QuasiFiniteFiberDegreeBound → JacobianFiberDegreeBound
def IrreducibilityInputStep : Prop := BaseIngredients → StandardSmoothCurveLocalDomain
def UltraproductFieldStep : Prop := BaseIngredients → UltraproductExistsAndFunctorial
def UltraproductPolynomialStep : Prop := BaseIngredients → UltraproductPolynomialTransfer
def UltraproductAlgebraicStep : Prop := BaseIngredients → UltraproductIntermediateFieldTransfer
def UltraproductTranscendenceStep : Prop := BaseIngredients → UltraproductTranscendenceTransfer
def UltraproductDegreeStep : Prop := BaseIngredients → AlgebraicElementsInCompositum
def UltraproductFieldDegreeStep : Prop := BaseIngredients → UltraproductIntermediateFieldTransfer → UltraproductTranscendenceTransfer → AlgebraicElementsInCompositum → UltraproductAlgebraicInCompositum
def TwoGeneratorTranscendenceStep : Prop := BaseIngredients → PlanePresentationTranscendence
def minimalVectorStep : Prop := BaseIngredients → TwoElementRelation
def ConjugateTransferStep : Prop := BaseIngredients → UltraproductPolynomialTransfer → UltraproductTranscendenceTransfer → UltraproductAlgebraicInCompositum → PlanePresentationTranscendence → TwoElementRelation →
  UltraproductGeneratorsTransfer
def EllipseInputStep : Prop := BaseIngredients → InfiniteTranscendentalConjugates
def QuadraticEllipseStep : Prop := BaseIngredients → TranscendentalEmbeddingExtension
def MainImplication2 : Prop := BaseIngredients → PlanePresentationTranscendence → InfiniteTranscendentalConjugates → TranscendentalEmbeddingExtension → DirectionalRigidity
def CommonDenominatorStep : Prop := BaseIngredients → CommonDenominatorBound2
def integralSpecStep : Prop := BaseIngredients → PolynomialRootHeightBound5
def SpecializedRootHeightBoundOfRootBound : Prop := BaseIngredients → PolynomialRootHeightBound5 → SpecializedRootHeightBound2
def SpecializationHeightStep : Prop := BaseIngredients → UltraproductExistsAndFunctorial → UltraproductPolynomialTransfer → UltraproductGeneratorsTransfer → DirectionalRigidity → CommonDenominatorBound2 → SpecializedRootHeightBound2 →
  SpecializationHeightBound5
def SectionHeightInputStep : Prop := BaseIngredients → StandardGradedFiltrationsExist
def UltraproductBoundStep : Prop := BaseIngredients → UltraproductValuationRingOfFiltrations
def BoundedSetArithmeticStep : Prop := BaseIngredients → GradedFiltrationLinearBounds
def BoxEstimateStep : Prop := BaseIngredients → EmbeddingFiberIntegralBound
def BoxCountingStep : Prop := BaseIngredients → InverseSquareDiskIntegralBound
def BoxCombinationStep : Prop := BaseIngredients → EmbeddingFiberIntegralBound → InverseSquareDiskIntegralBound → EmbeddingMassProductBound
def DegreeHeightStep2 : Prop := BaseIngredients → LocalLogarithmicFormCriterion
def FrameHeightStep : Prop := BaseIngredients → FrameHeightBounds
def LocalRingStep : Prop := BaseIngredients → LocalRingProperties
def sectionLawsStep : Prop := BaseIngredients → SectionEvaluationProperties
def PointEvaluationOfLocalRingProperties : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties
def ProjectiveEvaluationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → ProjectiveEvaluationCriterion
def UltrafilterPointStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → UltrafilterPointExistence
def CoefficientSizeTransferStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → ValuationSpecializationProperties
def ProperCoverBoundStep : Prop := BaseIngredients → LocalRingProperties → UltraproductExistsAndFunctorial → UltraproductValuationRingOfFiltrations → UltrafilterPointExistence → ValuationSpecializationProperties → UniformProperCoverBounds
def FiberCoverInputStep : Prop := BaseIngredients → LocalRingProperties → RegularOnInfPullbackDecomposition
def FiberCoverBoundStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → GradedFiltrationLinearBounds → UniformProperCoverBounds → RegularOnInfPullbackDecomposition → UniformFiberCoverBounds
def UniformizerRestrictionStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → RestrictionProperty
def PointEvaluationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → CurvePointEvaluationProperties
def DedekindRegularStep : Prop := BaseIngredients → AffineRegularFunctionsDedekind
def ParameterDifferentialStep : Prop := BaseIngredients → ParameterDifferentialProperties
def GeometricIntegralityStep : Prop := BaseIngredients → StandardSmoothCurveLocalDomain → SmoothConnectedGeometricallyIntegral
def PlanePresentationStep : Prop := BaseIngredients → PlanePresentationBaseChange
def DepthScalingStep : Prop := BaseIngredients → CurvePointEvaluationProperties → InfiniteDepthScaling
def SectionHeightStep : Prop := BaseIngredients → StandardGradedFiltrationsExist → EmbeddingMassProductBound → LocalLogarithmicFormCriterion → FrameHeightBounds → ParameterDifferentialProperties → InfiniteDepthScaling → HeightBoundOfSectionData
def CanonicalSemiampleStep : Prop := BaseIngredients → PositiveGenusCanonicalSemiample
def CanonicalChartStep : Prop := BaseIngredients → StandardSmoothDualisingDerivation → LocalRingProperties → CanonicalChartExistence
def AlmostSuperadditiveStep : Prop := BaseIngredients → LocalRingProperties → NodalLocalWeightProperties
def SmoothLocusStep : Prop := BaseIngredients → LocalRingProperties → NodalLocalWeightProperties → SmoothLocusProperties
def AtlasStep : Prop := BaseIngredients → JacobianIdealSelfGenerated → SmoothLocusProperties → FiniteChartCover
def AffineFiberEvaluationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → RestrictionProperty → CurvePointEvaluationProperties → AffineFiberEvaluationProperties
def SmoothFiberMembershipStep : Prop := BaseIngredients → IndependentDerivationsAtDualisingZero → DerivationDependence → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → AffineRegularFunctionsDedekind → SmoothLocusProperties →
  AffineFiberEvaluationProperties → SmoothFiberLocusMembership
def BoundedRepresentationStep : Prop := BaseIngredients → BoundedLinearSystemSolution → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → NodalLocalWeightProperties → SmoothLocusProperties → AffineFiberEvaluationProperties →
  SmoothFiberLocusMembership → ExistsFormOnSmoothFibers
def WeightedReductionStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → CurvePointEvaluationProperties → NodalLocalWeightProperties → AffineFiberEvaluationProperties → SmoothFiberLocusMembership
  → LocalDifferentialGeneration
def FiberSpecializationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → CurvePointEvaluationProperties → ParameterDifferentialProperties → NodalLocalWeightProperties →
  ExistsFormOnSmoothFibers → LocalDifferentialGeneration → FiberSectionSpecialization
def SmoothRestrictionStep : Prop := BaseIngredients → SmoothLocusOfJacobianDerivation → SmoothLocusProperties → SmoothRestrictionOfSmoothFibers
def SmoothFiberExistenceStep : Prop := BaseIngredients → SmoothConnectedGeometricallyIntegral → SmoothLocusProperties → SmoothRestrictionOfSmoothFibers → SmoothFiberExistence
def FunctionFieldUniquenessStep : Prop := BaseIngredients → SectionEvaluationProperties → RestrictionProperty → AffineRegularFunctionsDedekind → AffineFiberEvaluationProperties → FiberFunctionFieldUniqueness
def ChartRigidityStep : Prop := BaseIngredients → SectionEvaluationProperties → SmoothFiberExistence → FiberFunctionFieldUniqueness → ChartRigidityOfFiniteModuli
def RestrictedPolynomialStep : Prop := BaseIngredients → LocalRingProperties → RelativeSemiampleFiniteCover
def PresentationRatioStep : Prop := BaseIngredients → LocalRingProperties → LocalPresentationRatioRegularity
def ImageScalingStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → PresentationImageScaling
def UniformChartScaleStep : Prop := BaseIngredients → JacobianFiberDegreeBound → SpecializationHeightBound5 → GradedFiltrationLinearBounds → PointEvaluationProperties → SectionEvaluationProperties → NodalLocalWeightProperties →
  AffineFiberEvaluationProperties → SmoothFiberLocusMembership → ChartRigidityOfFiniteModuli → UniformChartScaleBounds
def UniformSectionDataStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → UniformFiberCoverBounds → RestrictionProperty → CurvePointEvaluationProperties → NodalLocalWeightProperties → FiniteChartCover →
  FiberSectionSpecialization → RelativeSemiampleFiniteCover → LocalPresentationRatioRegularity → PresentationImageScaling → UniformChartScaleBounds → UniformSectionDataOfFiniteModuli
def FamilyRealizationStep : Prop := BaseIngredients → PositiveGenusCanonicalSemiample → CanonicalChartExistence → NodalLocalWeightProperties → RelativeSemiampleFiniteCover → PositiveGenusFamilyRealization
def FamilyHeightStep : Prop := BaseIngredients → PlanePresentationBaseChange → HeightBoundOfSectionData → UniformSectionDataOfFiniteModuli → FamilyHeightOfCanonicalAndPlaneBounds

structure AuxiliaryParameterEstimates : Prop where
  base_change2 : PresentationDerivationStep
  reduction_good : DerivationUniquenessStep
  kernel_finite : DerivationSpanStep
  torsion_injective : DerivationKernelStep
  tangent_space : JacobianDerivationStep
  formal_group : DualisingDerivationIdentityOfGeometry
  torsion_bound : CotangentStep
  tangent_torsion : TangentStep
  height_lower : SmoothnessCriterionStep
  height_upper : PlaneCurveChartStep
  canonical_height : AtlasCoverStep
  descent_map : NodeIdentitiesStep
  selmer_bound : DeterminantBoundStep2
  rank_bound : CramerQuotientChainStep
  lattice_covolume : IrreducibilityInputStep
  lattice_minimum : UltraproductFieldStep
  gap_principle : UltraproductPolynomialStep
  repulsion : UltraproductAlgebraicStep
  large_points_gap : UltraproductTranscendenceStep
  small_points : UltraproductDegreeStep
  counting_large : UltraproductFieldDegreeStep
  counting_small : TwoGeneratorTranscendenceStep
  sphere_packing : minimalVectorStep
  cone_bound : ConjugateTransferStep
  angle_bound : EllipseInputStep
  total_count : QuadraticEllipseStep
  final_bound : MainImplication2
  clearS : CommonDenominatorStep
  coeff_height_bound : integralSpecStep
  root_height_le_log : SpecializedRootHeightBoundOfRootBound
  discriminant_bound : SpecializationHeightStep
  resultant_bound : SectionHeightInputStep
  norm_bound : UltraproductBoundStep
  liouville_bound : BoundedSetArithmeticStep
  siegel_lemma : BoxEstimateStep
  aux_polynomial : BoxCountingStep
  vanishing_order : BoxCombinationStep
  zero_estimate : DegreeHeightStep2
  extrapolation2 : FrameHeightStep
  interpolation2 : LocalRingStep
  box_estimate2 : sectionLawsStep
  point_evaluation_fiber : PointEvaluationOfLocalRingProperties
  fiber_count : ProjectiveEvaluationStep
  specialization3 : UltrafilterPointStep
  transformed_size : CoefficientSizeTransferStep
  size_monotone : ProperCoverBoundStep
  cube_input : FiberCoverInputStep
  grid_bound : FiberCoverBoundStep
  column_bound : UniformizerRestrictionStep
  gram_det : PointEvaluationStep
  nondegenerate_pair : DedekindRegularStep
  isometry_mod_four : ParameterDifferentialStep
  lp_isometry : GeometricIntegralityStep
  hermitian_pairing : PlanePresentationStep
  theta_transport : DepthScalingStep
  unipotent_preserves : SectionHeightStep
  coset_reduction : CanonicalSemiampleStep
  frame_solution : CanonicalChartStep
  valuation_ring : AlmostSuperadditiveStep
  open_chart : SmoothLocusStep
  noetherian2 : AtlasStep
  sign_condition : AffineFiberEvaluationStep
  weight_simplex : SmoothFiberMembershipStep
  cut_weight : BoundedRepresentationStep
  block_compat : WeightedReductionStep
  exceptional_bound : FiberSpecializationStep
  graded_family : SmoothRestrictionStep
  trailing_coeff : SmoothFiberExistenceStep
  descent_step : FunctionFieldUniquenessStep
  descent_base : ChartRigidityStep
  first_counting_condition2 : RestrictedPolynomialStep
  second_counting_condition2 : PresentationRatioStep
  counting_total : ImageScalingStep
  tail_bound : UniformChartScaleStep
  growth_bound2 : UniformSectionDataStep
  closing_bound : FamilyRealizationStep
  main_theorem2 : FamilyHeightStep

structure ExplicitBoundsAndTwoVarietyInputs : Prop where
  heightInput5 : FamilyHeightOfCanonicalAndPlaneBounds
  heightResults : ProjectiveEvaluationCriterion
  nodeInput : JacobianDerivationExistenceAndSpan
  node_identities : NodeIdentities2
  finalInput2 : PositiveGenusFamilyRealization

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (b : BaseIngredients) : ExplicitBoundsAndTwoVarietyInputs :=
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
  have hLocal := s.main_theorem2 b hInitialBound hScaleComparison hAtlasEstimate
  ⟨hLocal, hFiber, hCopyLinear, hRankBound, hAtlasBound⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily

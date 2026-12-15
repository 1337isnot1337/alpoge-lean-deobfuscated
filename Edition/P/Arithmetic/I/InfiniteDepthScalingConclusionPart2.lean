/- Reading edition
Combines auxiliary parameter estimates with the scaling laws and model to establish lifted
constraints and derive the scaling conclusion for the imported auxiliary constant.
-/

import P.Arithmetic.L.LiftedConstraintsFromScalingModelPart2
import P.Arithmetic.I.InfiniteDepthScalingLawAssemblyPart3
import P.Arithmetic.G.GaussianModelAndFrameSpreadReductionPart2
import P.Arithmetic.T.TenthRootScaleBoundsPart2
import P.Arithmetic.A.AuxiliaryParameterPowerEstimatesPart2
import P.Arithmetic.M.MassAndAffineHeightBoundsPart2
import P.Arithmetic.P.PreliminaryScaleParameterAssemblyPart2
import P.Arithmetic.E.ExponentialHeightAndScaleEstimatesPart2
import P.Arithmetic.B.BoundedFiltrationArithmeticPart2
import P.Arithmetic.Z.ZeroWittRepresentationAndNetworksPart2
import P.Arithmetic.G.GradedFamilyRenamingAndAdaptationPart2
import P.Arithmetic.P.PairedLocalFactorComparisonPart2
import P.Arithmetic.G.GeodesicProfileShearErrorPart2
import P.Arithmetic.W.WittRepresentationShearInvariancePart2
import P.Arithmetic.S.SignedDigitShearReductionPart2
import P.Arithmetic.L.LocalFamilyTransformationCompositionPart2
import P.Arithmetic.R.RescaledPrimeMapDistanceBoundsPart2
import P.Arithmetic.C.CenteredFiltrationCrossTermBoundPart2
import P.Arithmetic.E.EquivarianceOfCenteredIndicatorsPart2
import P.Arithmetic.L.LayeredChainWeightEstimatesPart2
import P.Arithmetic.C.ChainTransferEndpointIdentitiesPart2
import P.Arithmetic.F.FiberwiseGramDistanceEstimatesPart2
import P.Arithmetic.E.EmbeddedGramAndAffineHeightBoundsPart2
import P.Arithmetic.E.EntropyCostZeroGeodesicProfilePart2
import P.Arithmetic.A.AdjacentChainStepEstimatesPart2
import P.Arithmetic.P.PartialTransferByChainShearsPart2
import P.Arithmetic.R.RenamingScaledPrimeImagesPart2
import P.Arithmetic.D.DistinctPrimePowerUnitsPart2
import P.Arithmetic.L.LatticeLogarithmicErrorBoundPart2
import P.Arithmetic.D.DyadicExponentBoundsForPrimeFramesPart2
import P.Arithmetic.S.ScaledGramErrorBudgetPart2
import P.Arithmetic.P.PointwiseSurvivalAndRenamingPart2
import P.Arithmetic.C.CenteredFiltrationQuadraticErrorPart2
import P.Arithmetic.M.MatchedEndpointWeightFibersPart2
import P.Arithmetic.G.GrowthBoundsForEndpointShearsPart2
import P.Arithmetic.R.RenamingConjugationAndScalingLawsPart2
import P.Arithmetic.M.ModularShearAndScalingSurjectivityPart2
import P.Arithmetic.D.DistinctPrimePowerUnitTransferPart2
import P.Arithmetic.W.WeightedFrameEstimateAssemblyPart2
import P.Arithmetic.P.PrimeFrameWeightedInputTransferPart2
import P.Arithmetic.B.BoundedPrimeFrameNetworkWitnessPart2
import P.Arithmetic.S.ShearedResiduesAndStepEstimatesPart2
import P.Arithmetic.P.PrimeFrameTowerLatticeOperationsPart2
import P.Arithmetic.P.PrimeFrameTowerEvaluationBoundsPart2
import P.Arithmetic.R.RenamedFrameNetworkTransferPart2
import P.Arithmetic.F.FixedIndicatorsAndAtomErrorBoundsPart2
import P.Arithmetic.C.CenteredIndicatorPerturbationBoundsPart2
import P.Arithmetic.R.RoundedWeightFactorNetworksPart2
import P.Arithmetic.C.CenteredIndicatorNormEstimatePart2
import P.Arithmetic.C.ConstrainedValueApproximationErrorsPart2
import P.Arithmetic.D.DepthOneShearCancellationPart2
import P.Arithmetic.L.LiouvilleRelationErrorAssemblyPart2
import P.Arithmetic.S.SimultaneousPrimeIdealReductionPart2
import P.Arithmetic.P.PositiveListSumAndSizeBoundsPart2
import P.Arithmetic.P.PrimeFrameAuxiliaryComparisonPart2
import P.Arithmetic.N.NormalizedRuleLiouvilleBoundsPart2
import P.Arithmetic.H.HeightCongruenceAndIdealReductionPart2
import P.Arithmetic.L.LargeScalePowerComparisonsPart2
import P.Arithmetic.D.DoubleExponentialAuxiliaryBoundsPart2

namespace ArithmeticCore.E.InfiniteDepthScaling

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  frameReduction2 := sizeParameter_holds
  stepTwo := parameter_estimates_of_growth_bounds
  stepThree := height_bounds_of_parameter_estimates
  stepFour := parameter_bounds_of_preconditions
  stepFive := scale_estimates_of_preconditions
  bounded_filtration_laws := baseLattice_holds
  valueRep := setupLattice_holds
  auxiliaryInput := graded_family_transfer_of_input
  orderBound3 := congruenceStep_holds
  sideInput := shear_profile_bound_of_input
  stepInput := shear_invariance_of_input
  contractionLaws := survives_bound_of_shear_bound
  contraction3 := localEval_holds
  integralRep2 := consequencePair_holds
  upperBound := distanceReduction_holds
  initialData10 := projectionBound_holds
  chainIndexLaws := chainLayout_exists
  projection3 := rectangleRepresentation_holds
  layeredWeight := weightBudget_holds
  firstStep := weightDecomposition_holds
  productExpansion := boxApprox_holds
  uniform_integral_group_laws := matrixBound_holds
  layeredContraction := shearStep_holds
  chainContraction := shearContraction_holds
  degreeBound26 := offDiagonal_holds
  towerHeight := latticeLipschitz_holds
  towerEstimate := fixedPointLattice_holds
  weightedLowerBound := initialStage_holds
  frameBound := exists_transfer_of_input
  towerComparison := exceptionalPrime_holds
  shearDisplacement := primeException_holds
  independence2 := growthControl_holds
  independentInput := renaming_result_of_scaling_laws
  pairedProcess2 := scaled_shear_nondegenerate_and_translate
  stabilizerLaws2 := frameLemma_holds
  degreeLower := transfer_of_initial_consequences
  uniformInput := normBound_holds
  frameExistence3 := descentStep_holds
  scaledReduction2 := weightLowerBound_holds
  jointInput := intersectionBound_holds
  localLattice2 := frame_approximation_properties
  frameEvaluation := step_approximation_of_frame
  renamingControl := atomCount_holds
  towerBound8 := scaledDistance_holds
  corner := rectangleThreshold_holds
  pairComparison := witnessExistence_holds
  stageLowerBound := witnessCase_holds
  congruence := masterChain_holds
  liouville := liouville_of_reductions
  reduction := weightedColumn_holds
  atomBound := sizeBound_holds
  evaluationInput := primeSelection_holds
  pairedConsequence := distanceStep_holds
  finalConclusion := liouvilleCongruence_holds
  chartSize := parameterChoice_holds
  auxiliary_constant_growth_bounds := auxiliary_growth_bounds_of_input

theorem lifted_constraints_for_imported_bound : LiftedConstraints.uniformLiftedModelRealization importedAuxiliaryConstant := lifted_constraints_of_scaling_model G.bounded_plane_model_exists2 infinite_depth_scaling_laws slope_one_ingredients

theorem scaling_for_imported_bound : uniformRulePrimeRealization importedAuxiliaryConstant := LiftedConstraints.rule_estimates_of_lattice_models importedAuxiliaryConstant lifted_constraints_for_imported_bound

end ArithmeticCore.E.InfiniteDepthScaling

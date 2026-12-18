/- Reading edition
Assembles the component theorems for the order module into a single parameter bundle and
applies the top-level combination lemma to deduce the main order statement.
-/

import P.GeometricBounds.C.ClosedPolygonIsoperimetricBound
import P.GeometricBounds.O.OrderedKernelFromPlanarBound
import P.GeometricBounds.C.ConjugationKernelFromOrder
import P.GeometricBounds.R.ReducedWordNormalForm
import P.GeometricBounds.R.ReducedWordWeightCalculus
import P.GeometricBounds.C.CofinalityFromWordCalculus
import P.GeometricBounds.C.CofinalWeightFromOrderedWords
import P.GeometricBounds.S.SubsetWordSignCharacters
import P.GeometricBounds.A.AdjacentSwapAutomorphisms
import P.GeometricBounds.A.AdjacentInvarianceFromWords
import P.GeometricBounds.A.AdjacentInversionInduction
import P.GeometricBounds.P.PermutationLiftsFromAdjacentSwaps
import P.GeometricBounds.R.ResidualSequenceFromNormalForm
import P.GeometricBounds.P.PermutationLiftSystemAssembly
import P.GeometricBounds.L.LocalTransportCoverExistence
import P.GeometricBounds.H.HolomorphicLiftIntoSquareSummableSpace
import P.GeometricBounds.L.LogNormSqLaplacianIdentity
import P.GeometricBounds.N.NormalizedCoordinateGradientBound
import P.GeometricBounds.S.SummableKernelAreaInequality
import P.GeometricBounds.P.ProbabilityFormsOnSummableSequences
import P.GeometricBounds.S.StokesFormulaForPerforatedDiscs
import P.GeometricBounds.L.LogarithmicGrowthFluxLowerBound
import P.GeometricBounds.L.LaplacianMassFromStokesAndFlux
import P.GeometricBounds.S.SmallWeightedCirclesFromFiniteMass
import P.GeometricBounds.P.PlaneBoundFromMassAndStokes
import P.GeometricBounds.F.FinitenessOfWeightedVanishingLocus
import P.GeometricBounds.C.ComplexPlaneLocalPartitionOfUnity
import P.GeometricBounds.L.LocallyUniformHolomorphicConvergence
import P.GeometricBounds.F.FiniteDimensionalLTwoPeakBound
import P.GeometricBounds.S.SeparatedSubsetTransport
import P.GeometricBounds.C.ConfigurationCoverFromLocalTransport
import P.GeometricBounds.M.MeromorphicConfigurationMonodromyShift
import P.GeometricBounds.C.ConfigurationCoverPullbacks
import P.GeometricBounds.P.PrincipalCoverSectionLifting
import P.GeometricBounds.F.FiberBoundFromBoxEstimates
import P.GeometricBounds.C.CompactCoverDimensionBound
import P.GeometricBounds.T.TranslatedHolomorphicUltralimits
import P.GeometricBounds.T.TerminalCompanionSection
import P.GeometricBounds.G.GenericRootAssemblyFromLocalSections
import P.GeometricBounds.L.LiftedCurveSectionsAndFiberNorms
import P.GeometricBounds.E.ExceptionalFibersViaNormProducts
import P.GeometricBounds.F.FiniteCoverExclusionOfBasePoints
import P.GeometricBounds.E.EquivariantGaugeFromOrbitWeights
import P.GeometricBounds.C.ConnectionFromProbabilityForms
import P.GeometricBounds.T.TraceEstimatesFromLiftedCurveSections
import P.GeometricBounds.L.LoopBoundsFromLiftedPathTraces
import P.GeometricBounds.C.CuspChartBoundaryIntegralDecomposition
import P.GeometricBounds.B.BoundaryPeriodsFromCuspLoopBounds
import P.GeometricBounds.T.TotalShiftBoundFromPlaneEstimates
import P.GeometricBounds.W.WeightedHeightBoundForIntegralPoints
import P.GeometricBounds.C.CoverCriterionFromCurveBound

namespace ArithmeticCore.MilnorWood2.Order

theorem word_order_and_analytic_steps : WordOrderAndAnalyticSteps where
  initialInput2 := planar_support_geometry
  inputData := ordered_kernel_from_planar_bound
  derivedInput := conjugation_kernel_from_order
  normalForm := exists_unique_reduced_word
  branch := word_weight_properties_of_normal_form
  normalBranch := cofinality_from_word_calculus
  branchData := cofinal_weight_from_word_calculus
  baseCondition4 := subset_word_properties
  hOrderBase2 := bivariate_swap_properties
  branchSpec := adjacent_invariance_from_words
  hOrderStep := adjacent_inversion_induction
  intermediateCondition := permutation_lifts_from_adjacent_lifts
  residual := residual_sequence_from_normal_form
  residualReduction := permutation_lift_system_assembly
  hOrderInput2 := local_transport_cover_existence
  sizeBound6 := holomorphic_l2_lift
  logNormSq2 := log_norm_sq_laplacian_identity
  combinedBound3 := probability_bound_from_log_norm
  growthBound6 := summable_kernel_area_bound
  growthCombined := probability_form_estimates_of_bounds
  massInput := stokes_from_box_estimates
  massAux := log_growth_flux_lower_bound
  mass := laplacian_mass_from_stokes_flux
  derivedAux := arbitrarily_small_weighted_circles
  heightBound25 := plane_bound_from_mass_and_stokes
  vanishingFiber := vanishing_locus_fiber_bound
  partition := exists_projective_partition_of_unity
  boxInput := holomorphic_limit_from_box_estimates
  boxAux := finite_dimensional_l2_peak_bound
  terminalInput := separated_subset_transport
  initialStage := configuration_cover_system_of_inputs
  initialData5 := meromorphic_monodromy_shift
  additionInput := configuration_cover_pullbacks
  cellInput := principal_cover_local_sections
  existsCoverBound := fiber_bound_of_box_estimates
  volumeGrowth := finite_dim_section_bound
  limit := directional_derivative_limit_step
  arithmeticStep := weighted_section_existence_of_inputs
  genericSequence := generic_root_assembly
  cellStage := curve_sections_from_local_sections
  shrinkStage := exceptional_fibers_from_zero_bound
  shrink := finite_fiber_removal_of_box_estimates
  gauge := equivariant_potential_of_inputs
  connection := connection_from_probability_forms
  gaugeStage := trace_estimates_from_curve_sections
  loopPeriod := loop_bound_from_trace_estimates
  dualInput3 := boundary_integral_decomposition
  period := boundary_periods_from_loop_bounds
  periodReduction := total_shift_from_plane_bound
  parameterBound5 := weighted_height_of_integral_point
  parameterReduction := cover_criterion_from_curve_bound

theorem order_properties_assembled : SimpleRootTowerLiftFromBoxEstimates := lift_reduction_of_ingredients word_order_and_analytic_steps

end ArithmeticCore.MilnorWood2.Order

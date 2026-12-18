/- Reading edition
Collects the established calculus, weighted estimates, cover properties, and extension
arguments into the structure of auxiliary inputs for the final proof.
-/

import P.GeometricBounds.A.AuxiliaryEstimatesExtensionOutput
import P.GeometricBounds.R.RestrictedCoverL2Estimate
import P.GeometricBounds.F.FiniteCoverSectionTransfer
import P.GeometricBounds.L.LimitTransferAssembly
import P.GeometricBounds.S.SmoothReciprocalCutoff
import P.GeometricBounds.C.CubicCutoffLeviBound
import P.GeometricBounds.C.ClosedFormsAntisymmetricTests
import P.GeometricBounds.S.SupremumWeightLimitIdentity
import P.GeometricBounds.D.DiagonalSubsequenceExtraction
import P.GeometricBounds.P.PolynomialComplementPseudoconvexity
import P.GeometricBounds.M.MainAssemblyNormSquare
import P.GeometricBounds.F.FirstOrderWirtingerCalculus
import P.GeometricBounds.C.ComplexDifferentialOperatorsOnCovers
import P.GeometricBounds.C.CoverLocalSectionGerms
import P.GeometricBounds.D.DirectionalDerivativeLimitStep
import P.GeometricBounds.T.TubeNeighborhoodMeasureBound
import P.GeometricBounds.L.LogNormSquarePlurisubharmonicity
import P.GeometricBounds.S.SectionImageMeasureTransfer
import P.GeometricBounds.D.DiagonalLimitOnCover
import P.GeometricBounds.C.ConvexPartitionOfUnity
import P.GeometricBounds.C.CauchySchwarzWeightedExpansion
import P.GeometricBounds.F.FiberInterpolationByDimensionInduction
import P.GeometricBounds.W.WeightedL2ProjectionIdentity
import P.GeometricBounds.S.SmoothRampIntegralProperties
import P.GeometricBounds.W.WeakDbarRegularity
import P.GeometricBounds.B.BoundedFunctionalIntegralRepresentation
import P.GeometricBounds.L.LeviFormCalculusRules
import P.GeometricBounds.H.HolomorphicDbarVanishing
import P.GeometricBounds.A.AffineHyperplaneFunctionFacts
import P.GeometricBounds.E.ExponentialWeightRearrangement
import P.GeometricBounds.H.HyperplaneFibreCover
import P.GeometricBounds.H.HolomorphicExtensionBySliceProjection
import P.GeometricBounds.E.ExponentialAuxiliaryEstimate
import P.GeometricBounds.T.TwistedEstimateByCoverPartition
import P.GeometricBounds.L.LocalizationOfTwistedIntegralEstimate
import P.GeometricBounds.W.WholeSpaceTwistedWeightEstimate
import P.GeometricBounds.A.AnalyticDimensionBoundWrapper
import P.GeometricBounds.W.WeakDbarSolutionByDuality

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

theorem weighted_l2_extension_steps : WeightedL2ExtensionSteps where
  firstOrderCalculus := first_order_complex_calculus
  secondOrderCalculus := second_order_calculus_facts
  boundedSlope := whole_space_twisted_estimate
  partitionInput := localize_twisted_estimate
  partition := convex_support_decomposition
  smoothTransitionPrimitive := weight_exhaustion_construction
  towerInput := weight_construction_assembly
  towerBound3 := exp_auxiliary_bound
  growthBound := log_plurisubharmonic_facts
  cut := cutoff_construction_step
  fixedPointInput := polynomial_complement_exhaustion
  almostFixedPoint := shiftOverlap_properties
  density := iSup_exp_log_weight_eq
  project := weighted_projection_identity
  compactnessInput := exists_l2_representative
  diagonal := exists_diagonal_subsequence
  localInput8 := archimedean_expansion_bound2
  germFacts := meromorphic_germ_dvr_facts
  leftBase := cover_measure_assembly
  formNormalization := chart_primality_step
  partitionStep := cover_twisted_estimate_of_partition
  decompose := weighted_projection_step
  combineStep := restricted_l2_estimate_assembly
  regularStep := weak_dbar_solution_of_duality
  regular := regularity_step
  normQuasiperiods := analytic_dimension_bound
  sliceExtension := extend_by_slice_projection
  offCoordinateLift := uniform_constant_of_log_input
  towerStep := weighted_bound_assembly
  towerRefine := tube_measure_bound
  diagonalSequence := diagonal_limit_on_cover
  limit := weighted_subsequence_step
  limitStep := limit_transfer_assembly
  scheme_geometric_inputs := finite_cover_structure_assembly
  extensionStep := hyperplane_fibre_identification
  extension := extension_estimate_step
  l2_extension_estimate := fiber_interpolation_of_extension

end ArithmeticCore.MilnorWood2.TensorValuationExtension

/- Reading edition
Assembles the bundle of auxiliary parameter estimates by supplying separately proved steps
for function fields, fiber products, degree reduction, local estimates, Taylor expansion
and vanishing order.
-/

import P.GeometricBounds.M.MixedRowsFiniteDifference
import P.GeometricBounds.G.GenericRealizationStep
import P.GeometricBounds.F.FunctionFieldFromInfiniteZeroSet
import P.GeometricBounds.C.CurveExistenceAffineChart
import P.GeometricBounds.C.CurveDegreeGenusStep
import P.GeometricBounds.C.ComponentRestrictionSpecialization
import P.GeometricBounds.S.ScaledImportSectionBounds
import P.GeometricBounds.V.VanishingLocusStep
import P.GeometricBounds.F.FiberProductCovering
import P.GeometricBounds.T.TowerGenusMassTransfer
import P.GeometricBounds.B.BoundedDegreeReduction
import P.GeometricBounds.B.BaseLocusFiniteStep
import P.GeometricBounds.C.CombinationSystemStep
import P.GeometricBounds.Z.ZeroSetImageIdeal
import P.GeometricBounds.C.CurveIndexGrowthStep
import P.GeometricBounds.P.PointsVolumeSectionCounting
import P.GeometricBounds.E.ExistsPointsStep
import P.GeometricBounds.L.LocalNullstellensatzSeparation
import P.GeometricBounds.T.TwistAtPointsLogWeight
import P.GeometricBounds.P.PositiveVolumeStep
import P.GeometricBounds.S.SquareStepSlopeTransfer
import P.GeometricBounds.T.TaylorJetVanishingOrder
import P.GeometricBounds.F.FinalAssemblyStep
import P.GeometricBounds.F.FiberAvoidanceStep
import P.GeometricBounds.F.FiberSeparationMeanValue

namespace ArithmeticCore.MilnorWood2.Core

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  secondComponent2 := curve_function_field_exists
  firstComponent3 := fiber_product_covering
  secondComponent := bounded_degree_reduction
  localEstimate2 := fiber_separation_step
  taylor := taylor_expansion_step
  taylorBound := vanishing_locus_step
  localBound4 := zero_set_image_step
  firstEstimate := curve_existence_step
  vertexBound := curve_index_growth_step
  uncovered := fiber_avoidance_step
  uncoveredBound := base_locus_finite_step
  primary := local_nullstellensatz_step
  secondary := combination_system_step
  vertexEstimate := positive_volume_step
  normEstimate := points_volume_step
  taylor_estimate := exists_points_step
  starBound := twist_at_points_step
  star := square_step_implication
  components := generic_realization_step
  deep := admissible_specialization_step
  edgeBound := curve_degree_genus_step
  deep_bound := tower_genus_step
  between := mixed_rows_degree_step
  betweenEstimate := scaled_import_step
  main_volume_theorem := final_assembly_step

end ArithmeticCore.MilnorWood2.Core

/- Reading edition
Packages the individually proved stage lemmas into the auxiliary parameter estimate
structure and combines it with box estimates to derive the ordered level conclusions.
-/

import P.GeometricBounds.O.OrderPackageAssembly
import P.GeometricBounds.C.ConcreteEstimatesAssembly
import P.GeometricBounds.N.NormalSubgroupCoveringDegrees
import P.GeometricBounds.D.DiscPullbackLogGrowth
import P.GeometricBounds.P.PeriodicLiftsAndConnectionEstimates
import P.GeometricBounds.B.BoundaryPeriodIntegralEstimate
import P.GeometricBounds.C.ConnectionGaugeFiberSums
import P.GeometricBounds.S.ShrinkBoundCuspCharts
import P.GeometricBounds.L.LimitBoundSectionSelection
import P.GeometricBounds.T.TowerMonodromyBound
import P.GeometricBounds.R.RootControlFromCompactness
import P.GeometricBounds.P.PuncturedDiskLiftExistence
import P.GeometricBounds.P.PuncturedPlaneLiftExistence
import P.GeometricBounds.E.EndpointLiftContinuity
import P.GeometricBounds.C.ConvexDomainLiftExtension
import P.GeometricBounds.A.AnalyticOrderAndLogGrowth
import P.GeometricBounds.M.MeromorphicExtensionsAndChartAgreement
import P.GeometricBounds.P.PartialExponentialWinding
import P.GeometricBounds.D.DualCombinedMonodromyStage
import P.GeometricBounds.P.PolydiscChartFinalBound

namespace ArithmeticCore.MilnorWood2.OrderedLevels

theorem tower_cover_and_lift_steps : TowerCoverAndLiftSteps where
  baseChange12 := ordered_level_covering_properties
  hDiscPull := disc_pullback_compatibility
  limitStage := connection_bound_of_periodic_lifts
  periodStage := boundary_period_step
  connectionStage := connection_gauge_step
  shrinkBound := shrink_bound_step
  limitBound := limit_bound_step
  assembleStage := tower_bound_step
  genusBound := root_control_step
  levelData3 := lift_of_trivial_monodromy
  hLevelPair := punctured_plane_lift
  hEndpoint5 := lift_endpoint_continuous
  levelPair := convex_lift_step
  exportStage := log_growth_of_analytic_order
  exportAux := finite_family_chart_extension
  exportCombined := combined_export_step
  dualCombined := dual_combined_step
  finalStage := final_bound_step

theorem grid_extension_and_elimination (additionLawsExistIff : BoxEstimates) : OrderedLevelConclusions :=
  ordered_levels_of_stages additionLawsExistIff Order.word_order_and_analytic_steps (ArithmeticModel.common_chart_domain_reduction additionLawsExistIff) (ArithmeticModel.weighted_pointwise_bound_reduction additionLawsExistIff
    (ArithmeticModel.polydisc_mean_reduction additionLawsExistIff.hyperbolic_inputs_hold.holomorphicDiscAlgebra additionLawsExistIff.stepBound4 ArithmeticModel.polynomial_complement_facts)) tower_cover_and_lift_steps

end ArithmeticCore.MilnorWood2.OrderedLevels

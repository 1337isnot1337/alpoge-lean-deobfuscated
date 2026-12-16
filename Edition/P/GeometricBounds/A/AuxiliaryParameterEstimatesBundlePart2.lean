/- Reading edition
Assembles the full bundle of auxiliary parameter estimates by supplying each required
field with a previously established component theorem about residues, scaling, gluing and
heights.
-/

import P.GeometricBounds.C.CurvePullbackWeightVanishing
import P.GeometricBounds.F.FinalGlueReductionForMarkedSections
import P.GeometricBounds.L.LaurentReductionValuationSubring
import P.GeometricBounds.B.BasisChangeAndScalingTransfers
import P.GeometricBounds.W.WeightedFormFromModelEstimates
import P.GeometricBounds.M.MarkedHeightFromLocalModels
import P.GeometricBounds.R.ResiduePowersOfSmallCoordinates
import P.GeometricBounds.A.AckermannHeightBoundAssembly
import P.GeometricBounds.F.FiltrationSystemScalingProperties
import P.GeometricBounds.R.ResidueApproximationAtSimpleRoot
import P.GeometricBounds.G.GenusSystemBoxEstimates
import P.GeometricBounds.A.AdicCompletionRamificationModulus

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2

theorem point_height_reduction_steps : PointHeightReductionSteps where
  hFieldInput3 := residue_approximation_at_simple_root
  centeredComb := residue_reduction_valuation_ring
  maximal := residue_powers_of_small_coordinates
  scalingProps := form_relation_scaling_compatibility
  auxEstimate2 := final_glue_reduction2
  hMaximalEstimate := genus_system_box_estimates
  localInput9 := ramification_modulus
  hLocalAux13 := system_good_reduction_of_local_models
  hDerivedBound4 := point_bound_of_auxiliary_and_good_reduction
  pullbackVanishing := curve_pullback_weight_vanishing
  hTableEstimate := bound_of_auxiliary_and_pullback_vanishing
  hFinalInput8 := point_height_from_system_bounds2

end ArithmeticCore.MilnorWood2.Genus2.Scheme2

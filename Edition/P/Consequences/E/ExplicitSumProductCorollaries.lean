/- Reading edition
Combines a five-level tower bound for nonexceptional S-unit valuations with
counting, entropy and height estimates to prove both sum-product bounds.
-/

import P.Consequences.F.FiveLevelTowerAuxiliaryBound
import P.Consequences.E.ExplicitEntropyThresholdReduction
import P.Consequences.C.CoupledIntegerSeparationBounds
import P.Consequences.A.ArchimedeanFiberAndThresholdBounds
import P.Consequences.F.FiniteEntropyAndClassMedians
import P.Consequences.R.ResidueRecoveryAndProbabilityBounds
import P.Consequences.T.ThreeSetEstimateAssembly
import P.Consequences.C.CountingElementsOfBoundedHeight
import P.Consequences.B.BoundedPolynomialGridZeroCount
import P.Consequences.D.DiscriminantBoundsFromGeneratorHeights
import P.Consequences.E.EnergyBoundsViaFieldEmbeddings
import P.Consequences.R.RatioHeightsAndValuationObstruction
import P.Consequences.M.ManyTermGrowthFromThreeSets
import P.Consequences.E.ExponentialTowerGrowthEstimates

namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2

theorem s_unit_valuation_bound_five_level_tower : NonexceptionalSUnitValuationBound fun g =>
    StatementData.expTower 5 (10 ^ 8 * (g + 1) ^ 3) :=
    s_unit_valuation_bound_of_field_estimates log_discr_bound_of_generator_heights _ auxiliary_bound_five_level_tower

theorem three_set_and_many_term_bounds : ThreeSets2 ∧ ManyTerms2 :=
  cases_of_input_bound (three_set_estimate_of_inputs entropy_estimate_dyadic_threshold explicit_separation_estimate
      archimedean_fiber_estimate class_median_entropy_result explicit_residue_probability_bound) tower_growth_estimates
    many_terms_of_three_set_bound (valuation_obstruction_of_bounds card_bound_of_affine_height
        exceptional_grid_count_bound _ s_unit_valuation_bound_five_level_tower)

theorem importedThreeSetsBound : ThreeSets2 := three_set_and_many_term_bounds.1

theorem importedManyTermsBound : ManyTerms2 := three_set_and_many_term_bounds.2

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2

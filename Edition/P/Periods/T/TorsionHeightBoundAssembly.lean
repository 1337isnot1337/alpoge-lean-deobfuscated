/- Reading edition
Assembles several component results into torsion height bounds, existing for each
dimension and degree under the Gaussian hypothesis and computable under effective tangent
bounds.
-/

import P.Periods.R.RootsOfUnityHeightRescaling
import P.Periods.S.SeparatedThetaFixedClassBounds
import P.Periods.R.RationalizationSubgroupsOfThetaSections
import P.Periods.A.ArithmeticThetaSystemIndexReduction
import P.Periods.U.UniformTorsionByDimensionReduction
import P.Periods.S.SymplecticProjectionDimensionReduction
import P.Periods.R.RationalTorsionReductionToThetaSystems
import P.Periods.T.ThetaVanishingSubgroupIndexBound

namespace PeriodLatticeRealization

theorem torsion_height_bounds_of_hypotheses : ConditionalUniformTorsionBounds :=
  conditional_uniform_torsion_bounds torsion_reduction_to_theta_systems arithmetic_theta_index_reduction (exists_separating_projection_bound theta_vanishing_subgroup_near_rational) projection_dimension_reduction
    (separated_fixed_class_bound theta_height_bound)

end PeriodLatticeRealization

/- Reading edition
Combines eight previously established results, including a homogeneous equation
characterization of the level-two theta image and a dimension bound for homogeneous theta
polynomials.
-/

import P.Periods.W.WeightedThetaDimensionBound
import P.Periods.H.HomogeneousThetaPolynomialDimension
import P.Periods.L.LevelTwoThetaImageAndFibers
import P.Periods.U.UniformThetaLevelDivisibilityBounds
import P.Periods.A.AffineMatchingOfLevelTwoThetaValues

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2

theorem combined_theta_realization_results : LevelTwoThetaImageCharacterized ∧ weightedDimensionBound ∧ bigradedThetaDimensionBound ∧ ThetaSectionDimensionBound ∧
    ProjectiveEqualityIsAffine ∧ thetaLevelTwoEquivTranslate ∧ EventuallyRationalWronskianRelation ∧ ThetaIdealBaseChangeEventually :=
  ⟨level_two_theta_image_equations, weighted_dimension_bound, weighted_theta_polynomial_count_bound, theta_polynomial_finrank_le, theta_level_two_equiv_affine,
    theta_level_two_equiv_translate_proof, exists_uniform_theta_fibre_level, theta_relation_ideal_descends⟩

end PeriodLatticeRealization

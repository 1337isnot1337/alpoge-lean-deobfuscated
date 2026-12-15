/- Reading edition
Shows that weighted homogenization commutes with a coefficient ring homomorphism by
mapping the monomial sum and comparing polynomial supports.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirementsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open MvPolynomial

theorem mapLattice : weightedHomogenizeMapLaw := by
  intro ι s R R' _ _ σ w E U
  unfold weightedHomogenize2
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end ArithmeticCore.NumberFields.PositivelyHomogeneous

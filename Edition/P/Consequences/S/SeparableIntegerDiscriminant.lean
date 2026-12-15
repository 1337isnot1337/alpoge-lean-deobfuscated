/- Reading edition
Shows that an integer polynomial of positive degree has nonzero discriminant when its
image over the rationals is separable.
-/

module
public import P.Consequences.P.PolynomialSquareRunReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

open Polynomial

theorem discr_ne_zero_of_separable_map_rat : SeparableImpliesDiscrNonzero := by
  intro g hpos hsep hdisc
  set G := g.map (Int.castRingHom ℚ) with hG
  have hdeg : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hres : resultant G (derivative G) = 0 := by
    have hEstimate : resultant G (derivative G) =
        resultant G (derivative G) g.natDegree (g.natDegree - 1) := by
      rw [natDegree_derivative, hdeg]
    rw [hEstimate, hG, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdisc, mul_zero, map_zero]
  exact (resultant_eq_zero_iff.mp hres).2 hsep

end ArithmeticResults.DiscriminantIdealSquareCriterion

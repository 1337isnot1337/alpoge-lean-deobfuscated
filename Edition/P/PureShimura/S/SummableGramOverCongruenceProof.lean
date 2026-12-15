/- Reading edition
Proves that powers of the block minimal Gram quantity over congruence translates are
dominated by a polynomial in the norm times a summable weight. The proof draws on
projective theta invariance and a period coordinate topology.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open PureShimura2.EntrywiseAnalyticAt (blockMinGram)

theorem convolveMatrix (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : SummableGramOverCongruence := fun D => by
  obtain ⟨c, u, hSumCondition, h⟩ := (EntrywiseAnalyticAt.P.discriminant_estimates_le_bound (M := 3) ⟨cn, L.bounded_frobenius_prime_holds, L.domain_automorphism_properties3, L.cayley_param_bijection, height_bound_of_offdiag, L.canonical_heights_holds3⟩ (EntrywiseAnalyticAt.P.base_point_mem_domain (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, hSumCondition.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : blockMinGram D (act2 γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖act2 γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end PureShimura2.Z.Lattice5

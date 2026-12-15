/- Reading edition
Proves three auxiliary statements: coincidence of algebraically constrained Lipschitz
families, height bounds for coefficients of algebraic power series, and a bound on the
product of primes of bad reduction.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.P.PolynomialGridVanishingAndHeights
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds
import P.PureShimura.I.ImplicitGraphRigidity
import P.PureShimura.P.PowerSeriesSolutionHeights
import P.PureShimura.P.PadicApproximationOfBoundedAlgebraics
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open GeometricPointStabilizers.HasBoundedProjectiveCoords

theorem hBalanced4 : AlgebraicLipschitzFamilyCoincidence := ImplicitGraphRigidity.exists_eq_near_of_algebraic_relations

theorem series_coeff_height_bound : AlgebraicSeriesCoeffHeightBound := fun d J => PowerSeriesSolutionHeights.power_series_coeff_height_bound (fun _ _ _ hpNeZero z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 hpNeZero,
  integral_bound_leadingCoeff hpNeZero z h _ (.inl rfl), integral_bound_leadingCoeff hpNeZero z h _ (.inr rfl)⟩) d J fun _ => support_card_and_exponent_bounds le_rfl

theorem bad_prime_product_bound : BoundedBadPrimeProduct := fun n => by
  obtain ⟨c, h⟩ := hse n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, hRSpec, hRBound, r1, r2, hImageEq⟩ := isUniformizerFor.exists_bounded_denominator_and_padic_approx (fun L _ _ => exists_complex_auto_extending) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, hRSpec, hRBound, r1, r2, fun p v => hImageEq p v.ν v.σ v.add7 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end PureShimura2.TangentSymplecticCorrespondence

/- Reading edition
Proves numberFieldVanishingReduction transferBound via k^2 ≤ transferBound k,
integral-coordinate coding, prime selection, Witt norm factorization, and null transfer.
-/

import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions
import P.ExplicitBounds.I.IntegralCoordinateDataExistence
import P.ExplicitBounds.P.PowerCoordinateNormPolynomial
import P.ExplicitBounds.P.PowerBasisPolynomialCoding
import P.ExplicitBounds.W.WittVectorNormFactorization
import P.ExplicitBounds.P.PrimeSelectionForIntegerNullVanishing
import P.ExplicitBounds.I.IntegerToNumberFieldNullTransfer
import P.Arithmetic.N.NumberFieldVanishingTransferBounds

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer


theorem transferBound_satisfies_vanishing_reduction : ArithmeticCore.numberFieldVanishingReduction transferBound := by
  refine ⟨sq_le_transfer_bound, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk hSk hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ hBound hz hρ hu hM hMAux
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integral_coordinate_data F d hF
  obtain ⟨Nf, hNfSpec, hNfCoeffHeight, hNfBound⟩ := exists_bounded_norm_polynomial hT
  have hQ : (0 : ℝ) < ((Q + 1) * transferBound k : ℕ) := by
    have : 0 < transferBound k := by
      unfold transferBound coordinateHeightFactor; positivity
    positivity
  obtain ⟨ρ', hRhoDegree, hRhoCoeffHeight, hRhoEq⟩ :=
    exists_integer_coordinate_polynomials hT k ρ (J / ((Q + 1) * transferBound k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, hpNotDvdProd, hkp, hPSpec⟩ := exists_prime_integer_null_vanishing F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk hSk hnk hNfSpec hNfCoeffHeight hNfBound hRhoDegree hRhoCoeffHeight hRhoEq hC hJ₀ hBound hz hρ hu
    hM hMAux
  have hPNotDvdDelta : ¬ (p : ℤ) ∣ Δ := fun h => hpNotDvdProd (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := exists_witt_homs_prod_eq_norm hT p hPNotDvdDelta
  refine ⟨p, hp, σ, fun h => hpNotDvdProd (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    number_field_null_of_integer_null hT hNfBound (fun i => (hρ i).1) hRhoEq hPNotDvdDelta hσ hPSpec⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (sq_le_transfer_bound k) |>.trans_lt hkp

end ArithBounds.IntegralCoordinateTransfer

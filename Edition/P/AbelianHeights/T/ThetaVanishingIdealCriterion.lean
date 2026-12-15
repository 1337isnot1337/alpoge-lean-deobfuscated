/- Reading edition
Characterizes polynomials vanishing on all theta values over the Siegel space through
vanishing of an associated coefficient family, and assembles this into a theta relation
criterion.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem vanishes_iff_coeff_vanish {g M : ℕ} (hM : 0 < M)
    (hfin : exponent_fibers_finite g M) (hSummable17 : poly_hasSum_expansion g M)
    (huniq : exp_series_coeffs_unique g) (hScaleEq24 : coeff_cyclotomic_and_integral g M)
    (R : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), sourceSiegel τ →
      eval (thetaEvalVector M τ z) R = 0) ↔ ∀ A v, polyFourierCoeff R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun shiftPair3 => polyFourierCoeff R shiftPair3.1 shiftPair3.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ hSumNe
      have hne' : ∑ m ∈ R.support, R.coeff m * monomialFourierCoeff m A' v' ≠ 0 := hSumNe
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (hScaleEq24 hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := hSummable17 hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := hSummable17 hM R τ z hτ
    have h0 : HasSum (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        polyFourierCoeff R shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem theta_vanishing_assembly : ideal_galois_stable_assembly := by
  intro g M hM hcomp hfin hSummable17 huniq hScaleEq24 hCompat htc φ k hk hφ σ hσ P hExistsElem2
  have key := fun R => vanishes_iff_coeff_vanish hM hfin hSummable17 huniq hScaleEq24 R
  calc P ∈ thetaImageVanishingIdeal g M
      ↔ ∀ d e A v, polyFourierCoeff (bihomogeneousPart d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, polyFourierCoeff (bihomogeneousPart d e
          (twistedThetaSubstitution σ (galoisTwistPhase M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, hCompat φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ twistedThetaSubstitution σ (galoisTwistPhase M k) (P.map (φ : ℂ →+* ℂ)) ∈ thetaImageVanishingIdeal g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end ArithmeticCore.AbelianHeights2

end

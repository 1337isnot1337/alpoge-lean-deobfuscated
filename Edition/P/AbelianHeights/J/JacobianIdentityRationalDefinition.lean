/- Reading edition
States that the theta Jacobian identity is cut out by linear functionals whose values on
monomials lie in a cyclotomic-type subfield, and records a reduction deriving this from
other hypotheses.
-/

module

public import P.AbelianHeights.T.ThetaDerivativeFourierGaloisCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

def jacobianIdentityLinearlyDefined (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ ×
        MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ levelSquaredCyclotomicField M ∧
        ℓ i (0, monomial m 1) ∈ levelSquaredCyclotomicField M) ∧
      ∀ A B, thetaJacobianIdentity M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def jacobianDefinabilityReduction : Prop :=
  ∀ g M : ℕ, thetaDerivativeFourierExpansion g M → thetaMonomialCoeffArithmetic g M → exp_series_coeffs_unique g →
    jacobianIdentityLinearlyDefined g M

end ArithmeticCore.AbelianHeights2

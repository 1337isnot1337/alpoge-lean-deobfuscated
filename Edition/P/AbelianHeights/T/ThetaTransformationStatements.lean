/- Reading edition
Defines two statements about theta transformation laws under level M symplectic matrices,
one forcing the linear map to be the inverse transpose of the automorphy factor, one
equating the squared multiplier with its determinant.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierDeterminantStatement

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

def thetaTransformMatrixDetermined : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaSeries M τ z c) →
            IsUnit (siegelDenominator γ τ).det ∧ A = (siegelDenominator γ τ)⁻¹ᵀ

def thetaMultiplierSquareDet : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaSeries M τ z c) →
            h 0 ^ 2 = (siegelDenominator γ τ).det

end ArithmeticCore.AbelianHeights2

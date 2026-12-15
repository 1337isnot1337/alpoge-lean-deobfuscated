/- Reading edition
States that for symplectic integer matrices in a congruence subgroup, the squared theta
function transforms by the determinant of cτ+d times an exponential quadratic factor.
-/

module
public import P.AbelianHeights.T.ThetaTransformationStatements
public import P.AbelianHeights.T.ThetaCharacteristicsAndQuasiperiodicity

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

def thetaSquareTransformation : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → IsCongruentToIdentity K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
        thetaWithComplexCharacteristic (siegelAction γ τ) 0 0 ((siegelDenominator γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (siegelDenominator γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (siegelDenominator γ τ)⁻¹ᵀ) *ᵥ z)) *
            thetaWithComplexCharacteristic τ 0 0 z ^ 2

end ArithmeticCore.AbelianHeights2

/- Reading edition
Defines the theta transformation multiplier condition under symplectic matrices and states
propositions that its square equals the determinant of cτ + d, up to constants, existence,
and a cocycle rule.
-/

module
public import P.AbelianHeights.T.ThetaNullModularTransformation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def isThetaMultiplier (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    thetaWithComplexCharacteristic (siegelAction γ τ) 0 0 ((siegelDenominator γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (siegelDenominator γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * thetaWithComplexCharacteristic τ 0 0 z

def thetaMultiplierSquareLaw : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → IsCongruentToIdentity K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ s : ℂ, isThetaMultiplier γ τ s →
        s ^ 2 = (siegelDenominator γ τ).det

def thetaMultiplierSquareUpToConstant : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → IsCongruentToIdentity 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ s : ℂ, isThetaMultiplier γ τ s →
        s ^ 2 = c * (siegelDenominator γ τ).det

def existsNormalizedThetaMultiplier : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → IsCongruentToIdentity K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ, isThetaMultiplier γ τ s ∧
        s ^ 2 = (siegelDenominator γ τ).det

def thetaMultiplierCocycle : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ s₁ s₂ : ℂ,
        isThetaMultiplier γ₁ (siegelAction γ₂ τ) s₁ → isThetaMultiplier γ₂ τ s₂ →
          isThetaMultiplier (γ₁ * γ₂) τ (s₁ * s₂)

def multiplierSquareReduction : Prop :=
  thetaMultiplierSquareUpToConstant → existsNormalizedThetaMultiplier → thetaMultiplierSquareLaw

end ArithmeticCore.AbelianHeights2

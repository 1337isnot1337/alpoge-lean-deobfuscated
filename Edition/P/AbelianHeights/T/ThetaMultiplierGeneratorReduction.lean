/- Reading edition
Defines the sign of the lower-right determinant mod 4, the elementary level-two
generators, and multiplier statements for each generator type, packaging them into a
reduction yielding a normalized theta multiplier.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierSquareStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def detMod4Sign (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def isLevelTwoGenerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ IsCongruentToIdentity 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def levelTwoGeneratedByElementary : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    IsCongruentToIdentity 2 γ → γ ∈ Submonoid.closure {δ | isLevelTwoGenerator δ}

def upperTranslationMultiplier : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ,
      isThetaMultiplier (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (siegelDenominator (fromBlocks 1 (2 • B) 0 1) τ).det

def lowerTranslationMultiplier : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ,
      isThetaMultiplier (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (siegelDenominator (fromBlocks 1 0 (2 • B) 1) τ).det

def diagonalUnitMultiplier : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → IsCongruentToIdentity 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ,
      isThetaMultiplier (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (siegelDenominator (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def normalizedMultiplierFromGenerators : Prop :=
  thetaMultiplierSquareUpToConstant → thetaMultiplierCocycle → levelTwoGeneratedByElementary →
    upperTranslationMultiplier → lowerTranslationMultiplier →
      diagonalUnitMultiplier → existsNormalizedThetaMultiplier

end ArithmeticCore.AbelianHeights2

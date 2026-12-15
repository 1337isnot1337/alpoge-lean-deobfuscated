/- Reading edition
States theta transformation laws under congruence symplectic matrices, including character
factors, uniqueness of the linear change of variables, and that the squared multiplier
equals det(Cτ+D).
-/

module
public import P.AbelianHeights.T.ThetaChartAndLiftingInterfaces
public import P.AbelianHeights.T.ThetaLevelStepInterfacesPart2
public import P.AbelianHeights.E.ExplicitThetaLevelConstantsPart2
public import P.AbelianHeights.T.ThetaLinearFormVanishing
public import P.AbelianHeights.T.ThetaMultiplierGeneratorReduction
public import P.AbelianHeights.T.ThetaTransformationStatements
public import P.AbelianHeights.T.ThetaProportionalityLatticeTranslates
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex FaltingsHeightBounds

def reductionLevelBound (g : ℕ) : ℕ :=
  ThetaLinearIndependence.thetaLevelThreshold3 g (siegelDomainConstant g)

def nonvanishingAtReductionLevel : Prop :=
  ∀ g M : ℕ, reductionLevelBound g ≤ M → JacobianNonvanishingOnSiegel g (siegelDomainConstant g) M

def thetaTransformDoubleLevel : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ContinuousThetaTransformAtLevel g N (2 * N)

def thetaTransformLevelTwelve : Prop :=
  ∀ g : ℕ, TransformDeterminantNormalized g 12

def nonvanishingForLargeLevel : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, ThetaLinearIndependence.thetaLevelThreshold3 g c ≤ M →
    JacobianNonvanishingOnSiegel g c M

def thetaTransformWithCharacter : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ → ∃ ε : ThetaCharacteristic g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧
        ∀ τ, sourceSiegel τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaSeries M τ z c

def doubleLevelFromCharacterTransform : Prop :=
  thetaTransformWithCharacter → thetaTransformDoubleLevel

def transformMatrixUniqueness : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaSeries M τ z c) →
            IsUnit (siegelDenominator γ τ).det ∧ A = (siegelDenominator γ τ)⁻¹ᵀ

def matrixUniquenessFromInputs : Prop :=
  thetaEvenLevelEquivTranslate → EvenLevelThetaNonvanishing → transformMatrixUniqueness

def existsSquareRootFactor : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    IsCongruentToIdentity 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧ ∃ s : ℂ,
      isThetaMultiplier γ τ s ∧ s ^ 2 = (siegelDenominator γ τ).det

def squareRootFactorFromInputs : Prop :=
  thetaMultiplierSquareUpToConstant → thetaMultiplierCocycle → levelTwoGeneratedByElementary →
    upperTranslationMultiplier → lowerTranslationMultiplier →
      diagonalUnitMultiplier → existsSquareRootFactor

def thetaNullSquareTransform : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    IsCongruentToIdentity 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
      thetaWithComplexCharacteristic (siegelAction γ τ) 0 0 ((siegelDenominator γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (siegelDenominator γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (siegelDenominator γ τ)⁻¹ᵀ) *ᵥ z)) *
          thetaWithComplexCharacteristic τ 0 0 z ^ 2

def thetaNullSquareFromInputs : Prop :=
  thetaMultiplierSquareUpToConstant → existsSquareRootFactor → thetaNullSquareTransform

def multiplierSquareEqDet : Prop :=
  transformMatrixUniqueness → thetaNullSquareTransform →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        IsCongruentToIdentity M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c =
              h z * thetaSeries M τ z c) →
              h 0 ^ 2 = (siegelDenominator γ τ).det

end ArithmeticCore.AbelianHeights2

/- Reading edition
Defines a local height normalization bound at finite places for theta-generated models,
and statements deriving a global height conclusion and eventual nonnegativity of finite
log norms from it and supporting inputs.
-/

module
public import P.AbelianHeights.R.RegularModelHeightFinitenessAssembly
public import P.AbelianHeights.H.HeightBaseChangeAndDiscriminants
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

def localHeightNormalizationBound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ N N₁ : ℕ, 0 < N ∧ normalizedRefAfterQuarticExt g M hM N₁ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → hasNormalizedRefForm hM ρ y N₁ →
        ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ a : L, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 L),
            ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
              Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.finLogNorm2 w

def heightBoundFromInputs : Prop :=
  localHeightNormalizationBound → baseChangeThetaModel → baseChangeModel → finLogNormBaseChange →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → AlgebraicElementsAreRational g M hM) →
    finLogNormNeBotStatement

def logNormNonnegFromInputs : Prop :=
  localHeightNormalizationBound → baseChangeThetaModel → baseChangeModel → finLogNormBaseChange →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → AlgebraicElementsAreRational g M hM) →
    finLogNormEventuallyNonnegative

end ArithmeticCore.AbelianHeights2

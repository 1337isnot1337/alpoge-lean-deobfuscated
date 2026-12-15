/- Reading edition
Defines propositions on theta transformation laws, local smoothness, frame nonvanishing,
uniform reduced bounds, cone closure, primality of the vanishing ideal and algebraic
dependence, plus the implications linking them.
-/

module
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements
public import P.AbelianHeights.P.PresentationConnectivityStatements
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

def thetaFunctionTransformationLaw : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T → isCompleteCharacteristicSystem M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : ThetaCharacteristic g M),
            thetaSeries M (symplecticAction2 γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * thetaSeries M τ z c

def thetaTransformationAssembly : Prop :=
  symplecticActionWellDefined2 → thetaCharacteristicIsTheta → thetaFunctionsSpannedByBasis2 → thetaFunctionNonvanishing →
    thetaFunctionTransformationLaw

def thetaConstantLocalSmoothness : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SymmetricIndex g → ℂ, ‖t‖ < ε → sourceSiegel (perturbedPeriod τ t)) ∧
    ∀ c : ThetaCharacteristic g M,
      ContDiffOn ℂ 1 (fun t => thetaConstant M (perturbedPeriod τ t) c) (Metric.ball 0 ε)

def reducedFrameNonvanishing : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0

def frameNonvanishingInvariance : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    (∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0) →
      ∃ f : Frame g M, thetaFrameDeterminant M (symplecticAction2 γ τ) f ≠ 0

def frameInvarianceReduction : Prop :=
  symplecticActionWellDefined2 → thetaFunctionTransformationLaw → thetaConstantLocalSmoothness →
    frameNonvanishingInvariance

def frameNonvanishingReduction : Prop :=
  symplecticActionWellDefined2 → siegelReductionExists → reducedFrameNonvanishing →
    frameNonvanishingInvariance → frameNonvanishing

def reducedThetaUniformBounds : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def coneClosureCriterion : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (thetaConstantCone g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧ eval x (characteristicMonomial T) ≠ 0) →
        x ∈ thetaConstantCone g M

def coneClosureReduction : Prop :=
  symplecticActionWellDefined2 → siegelReductionExists → thetaFunctionTransformationLaw → thetaConstantLocalSmoothness →
    reducedThetaUniformBounds → coneClosureCriterion

def thetaVanishingIdealPrime2 : Prop :=
  ∀ g M : ℕ, (thetaConstantVanishingIdeal g M).IsPrime

def primeIdealReduction : Prop :=
  thetaConstantLocalSmoothness → thetaVanishingIdealPrime2

def thetaAlgebraicDependence : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (ThetaCharacteristic g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ thetaConstantVanishingIdeal g M

def coneConstructionReduction : Prop :=
  thetaVanishingIdealPrime2 → thetaAlgebraicDependence → frameNonvanishing → thetaConstantLocalSmoothness →
    coneClosureCriterion → PrimitivePresentationExists → DiscriminantNonvanishingDense → SeparableCoverConnected →
      ImmersionImageOpenInZeroLocus → coneFromIdealWithMonomial

def levelTwoThetaNonvanishing : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ z : Fin g → ℂ, ∃ c : ThetaCharacteristic g 2, thetaSeries 2 τ z c ≠ 0

def monomialNonzeroReduction : Prop :=
  levelTwoThetaNonvanishing → completeSystemMonomialNonzero

end ArithmeticCore.AbelianHeights2

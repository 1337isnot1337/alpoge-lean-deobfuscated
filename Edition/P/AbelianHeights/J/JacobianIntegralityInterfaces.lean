/- Reading edition
Defines integrality of the scaled theta Jacobian via a monic polynomial with bounded
rational denominators, uniform level versions of Jacobian properties, and implications
deriving identities and continuity from presentations and invariance.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBounds
public import P.AbelianHeights.T.ThetaValueLocalApproximation
public import P.AbelianHeights.T.ThetaJacobianLocalInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open MvPolynomial

variable {g M : ℕ}

def JacobianIntegralWithDenominator (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → ThetaCharacteristic g M,
    ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), sourceSiegel τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * thetaConstant M τ c)
            (fun c => (t : ℂ) * thetaSeries M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (thetaWronskianDet M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def IntegralityLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → rationalWronskianRelation g M

def JacobianIntegralityLevel (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ JacobianIntegralWithDenominator g M (D g M)

def NormalizedBoundLevel (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ ScaledIntegralRefForm g M hM (N g M)

def DenominatorBoundFromIntegrality : Prop :=
  ∀ g M D : ℕ, 0 < D → JacobianIntegralWithDenominator g M D → integralWronskianEquation g M D

def JacobianInvariantLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ScaledJacobianInvariant g M

def DescendedContinuousLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → DescendedJacobianContinuous g M

def LocalPresentationLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → LocalPresentationExists g M

def JacobianIdentityLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → JacobianIdentityExists g M

def RationalJacobianIdentityLevel (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → RationalJacobianIdentityExists g M

def JacobianIdentityFromPresentation : Prop :=
  continuousIntegralRootIsRational → clearIntegralRootDenominator → thetaVanishingIdealPrime → positiveLevelThetaNonvanishing →
    ThetaSeriesAnalyticity → presentationNonzeroLocusDense → completeSystemMonomialNonzero →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → rationalWronskianRelation g M → ScaledJacobianInvariant g M →
      DescendedJacobianContinuous g M → LocalPresentationExists g M →
        JacobianIdentityExists g M

def DescendedContinuityFromInvariance : Prop :=
  PerturbedThetaSmoothness → ∀ g M : ℕ, 0 < M → ScaledJacobianInvariant g M → ZeroLocusContained g M →
    LocalPreimageApprox g M → DescendedJacobianContinuous g M

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

/- Reading edition
Defines polynomially weighted theta series and formulates criteria for their
differentiation, analytic continuation, and continuous extension of quotients satisfying
monic polynomial equations.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def positiveImaginarySymmetricPart (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def dual_joint_imported {M : ℕ} (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def weightedThetaTerm (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  eval (dual_joint_imported c n) P * exp (Real.pi * I * (dual_joint_imported c n ⬝ᵥ τ *ᵥ dual_joint_imported c n) +
    2 * Real.pi * I * (dual_joint_imported c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def weightedThetaSeries (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) : ℂ :=
  ∑' n : Fin g → ℤ, weightedThetaTerm M P τ c n

def directionQuadraticPolynomial (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def complexLineDifferentiable (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ positiveImaginarySymmetricPart g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def weightedThetaLocalMajorant : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ positiveImaginarySymmetricPart g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : ThetaCharacteristic g M) (n : Fin g → ℤ), ‖weightedThetaTerm M P τ c n‖ ≤ b n

def weightedThetaDifferentiability : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : ThetaCharacteristic g M),
    complexLineDifferentiable (fun τ => weightedThetaSeries M P τ c) ∧
    ContinuousOn (fun τ => weightedThetaSeries M P τ c) (positiveImaginarySymmetricPart g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => weightedThetaSeries M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ positiveImaginarySymmetricPart g} ∧
    ∀ τ ∈ positiveImaginarySymmetricPart g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => weightedThetaSeries M P (τ + t • D) c)
        (weightedThetaSeries M (P * directionQuadraticPolynomial D) τ c) 0

def thetaWeightedSeriesIdentities : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M),
    thetaConstant M τ c = weightedThetaSeries M 1 τ c ∧
      (τ ∈ positiveImaginarySymmetricPart g → ∀ p : SymmetricIndex g,
        normalizedThetaDerivative M τ c p = weightedThetaSeries M (X p.1.1 * X p.1.2) τ c)

def polynomialLineRegularity : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g)) →
    ∀ P : MvPolynomial σ ℂ, complexLineDifferentiable (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (positiveImaginarySymmetricPart g)

def thetaAndFrameLineRegularity : Prop :=
  ∀ g M : ℕ, (∀ c : ThetaCharacteristic g M, complexLineDifferentiable (fun τ => thetaConstant M τ c) ∧
      ContinuousOn (fun τ => thetaConstant M τ c) (positiveImaginarySymmetricPart g)) ∧
    ∀ f : Frame g M, complexLineDifferentiable (fun τ => thetaFrameDeterminant M τ f) ∧
      ContinuousOn (fun τ => thetaFrameDeterminant M τ f) (positiveImaginarySymmetricPart g)

def siegelIdentityPrinciple : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), complexLineDifferentiable F →
    ∀ τ₀, sourceSiegel τ₀ → (∀ᶠ τ in 𝓝[{τ | sourceSiegel τ}] τ₀, F τ = 0) → ∀ τ, sourceSiegel τ → F τ = 0

def siegelNonzeroLocusPreconnected : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), complexLineDifferentiable F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ sourceSiegel τ ∧ F τ ≠ 0}

def integralQuotientContinuousExtension : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, sourceSiegel τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, sourceSiegel τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | sourceSiegel τ} ∧
        ∀ τ, sourceSiegel τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def differentiabilityFromMajorant : Prop := weightedThetaLocalMajorant → weightedThetaDifferentiability

def identitiesFromDifferentiability : Prop := weightedThetaDifferentiability → thetaWeightedSeriesIdentities

def frameRegularityFromWeightedTheta : Prop :=
  weightedThetaDifferentiability → thetaWeightedSeriesIdentities → polynomialLineRegularity → thetaAndFrameLineRegularity

def quotientExtensionFromNonzeroLocus : Prop :=
  polynomialLineRegularity → siegelIdentityPrinciple → siegelNonzeroLocusPreconnected →
    integralQuotientContinuousExtension

end ArithmeticCore.AbelianHeights2

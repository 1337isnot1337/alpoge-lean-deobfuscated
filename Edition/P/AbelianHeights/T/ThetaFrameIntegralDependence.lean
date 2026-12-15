/- Reading edition
States theta scaling into reduced domains and integral dependence of bounded homogeneous
theta constant polynomials over theta frame polynomials, for large levels divisible by
four.
-/

module
public import P.AbelianHeights.W.WeightedThetaSumsAndSiegelReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def thetaReductionScaling : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (ThetaCharacteristic g M))
      (e' : Equiv.Perm (ThetaCharacteristic g 2)), IsReducedSiegel c τ' ∧ 0 < μ ∧
      (∀ a s, MatchesHalfLevelResidue a s → MatchesHalfLevelResidue (e a) (e' s)) ∧
      (∀ a, ‖thetaConstant M τ a‖ = μ * ‖thetaConstant M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖thetaFrameDeterminant M τ f‖ = μ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ' (e ∘ f)‖

def frameIntegralDependence (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) ℚ),
    P.IsHomogeneous (thetaFrameExponent g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ‖MvPolynomial.aeval (thetaConstant M τ) P‖ ≤ C * ‖thetaFrameDeterminant M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        MvPolynomial.aeval (thetaConstant M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (thetaFrameDeterminant M τ) (Q (m - j)) * MvPolynomial.aeval (thetaConstant M τ) P ^ j = 0

def frameIntegralDependenceEventually : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → frameIntegralDependence g M

end ArithmeticCore.AbelianHeights2

/- Reading edition
Defines positivity and correlation bounds for unary theta components, including
multiplicative shifts of small order up to sign, and their proposed implication for
nonvanishing at large imaginary part.
-/

module
public import P.Consequences.E.ExceptionalSubgroupsAndThetaNonvanishing

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane

def UnaryThetaNearOrthogonality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), hugePrimeThreshold ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, unaryThetaComponent c τ x * (starRingEnd ℂ) (unaryThetaComponent c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖unaryThetaComponent c' τ x‖ ^ 2)

def UnaryThetaSmallOrderCorrelationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), hugePrimeThreshold ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖unaryThetaComponent c τ (a * x)‖ * ‖unaryThetaComponent c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖unaryThetaComponent c' τ x‖ ^ 2)

def ThetaNonvanishingOfCorrelationBounds : Prop :=
  UnaryThetaConcentrationBounds → UnaryThetaNearOrthogonality → UnaryThetaSmallOrderCorrelationBound → LargeImThetaSumNonvanishing

end ArithmeticResults

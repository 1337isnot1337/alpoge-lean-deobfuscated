/- Reading edition
Defines a local approximation property for torsion data with integral series coefficients
and valuation bounds on truncation errors, together with a sufficient set of hypotheses.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def LocalTorsionSeriesApproximation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (specialJFamily j₀ t₀).toAffine.Point)
    (P₀ : (specialJFamily j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = specialJAutomorphismX j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((specialJFamily j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧ IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (torsionInvariant (specialJFamily j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv2 (specialJFamily j₀ t₀) - j₀)) ≤
              w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) ^ μ

def LocalApproximationOfTorsionInputs : Prop :=
  OddDivisionPolynomialCriterion → IntegralTorsionSeriesLift → AdaptedTorsionInvariantExpansion → AdaptedLiftCoefficientIntegrality → LocalTorsionSeriesApproximation

end ArithmeticResults

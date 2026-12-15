/- Reading edition
Defines integrality and inverse substitution statements at j = 0 and 1728 and combines
them with local torsion hypotheses in a criterion for adapted lift integrality.
-/

module

public import P.Consequences.S.SpecialJInvariantTorsionLifts
public import P.Consequences.A.AdaptedLiftCoefficientCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def SpecialJTorsionInvariantIntegrality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, torsionInvariant (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def SpecialJAdaptedLiftInverse : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → IsNormalizedSchwarzianSolution (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      IsNormalizedSchwarzianSolution (j₀ : K) u⁻¹ ψ

def AdaptedLiftIntegralityOfLocalInputs : Prop :=
  AdaptedLiftUniversalPolynomials → VariableChangePointEquivalence → SpecialJLocalModelExistence → SpecialFiberTorsionSeparation → IntegralTorsionSeriesLift →
    AdaptedTorsionInvariantExpansion → SpecialJTorsionInvariantIntegrality → SpecialJAdaptedLiftInverse → AdaptedLiftCoefficientIntegrality

end ArithmeticResults

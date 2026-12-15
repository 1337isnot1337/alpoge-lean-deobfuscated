/- Reading edition
Establishes an asymptotic squared-norm upper bound for the weighted box sum of low-digit
partition elements associated with a nondegenerate map under admissible modulus and
antitone bounded profile hypotheses.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.W.WeightedReductionSumNormBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_low_digits_norm_sq_le : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * r) q →
      Uniform2 X →
      norm2 (E.piSuffixProd σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ :=
  reduction_sum_norm_sq_le

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end

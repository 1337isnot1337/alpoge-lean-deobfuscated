/- Reading edition
Bounds the metric distance between the low-digit weighted box sum and a truncated modulus
approximant, then deduces a quantitative squared-norm upper bound from nondegeneracy of
the approximant.
-/

module

public import P.Zeta.P.PrimePowerDigitExpansionNormBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_low_digits_sum_trunc_le (E : ZeroDensityData2 L) {r q : ℕ} (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q)
    (V : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ : ∀ j < r, dist (partitionValue E.w.W (E.upper_companion (j + 1) X)) (partitionValue E.w.W (truncModPow E (j + 1) V)) ≤ δ) :
    dist (E.piSuffixProd σ r X) (weightedTruncSum E σ V) ≤ E.A * δ := by
  unfold ZeroDensityData2.piSuffixProd weightedTruncSum
  refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (truncModPow E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [MetricCone.dist_smul_smul, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, sum_Ico_sub_succ σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) hDeltaNonneg

theorem norm_sq_low_digits_sum_le_of_dist (E : ZeroDensityData2 L) {r q : ℕ} (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q)
    (V : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : Uniform2 V) {δ : ℝ} (hDeltaNonneg : 0 ≤ δ)
    (hδ : ∀ j < r, dist (partitionValue E.w.W (E.upper_companion (j + 1) X)) (partitionValue E.w.W (truncModPow E (j + 1) V)) ≤ δ) :
    norm2 (E.piSuffixProd σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := weightedTruncSum_norm_sq_le E σ hσ h0 hU
  have hd := dist_low_digits_sum_trunc_le E σ X V hσ h0 hA hDeltaNonneg hδ
  have hNormNonneg : 0 ≤ norm2 (weightedTruncSum E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : norm2 (weightedTruncSum E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : norm2 (E.piSuffixProd σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.piSuffixProd σ r X) (weightedTruncSum E σ V) 0
    unfold norm2
    linarith [show dist (weightedTruncSum E σ V) 0 = norm2 (weightedTruncSum E σ V) from rfl]
  have hP0 : 0 ≤ norm2 (E.piSuffixProd σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have hADeltaNonneg : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 hDeltaNonneg
  calc norm2 (E.piSuffixProd σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end

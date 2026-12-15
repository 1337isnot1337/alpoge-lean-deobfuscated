/- Reading edition
Decomposes cut-out upper and lower projective profiles into weighted sums of tiered
indicator profiles plus a residual, and shows their sum equals the sum of cut-out input
profiles.
-/

module
public import P.AuxiliaryBounds.R.ResidualLowerProfileOfPiecewiseInput

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PiecewiseExcess
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem sum_tiered_profile_eq {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then indicatorWeight V else if j = m then t • indicatorWeight V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), weightedIndicatorSum2 U γ m μ + t * weightedIndicatorSum2 U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then weightedIndicatorSum2 U γ m μ else 0) + (if i = m then t * weightedIndicatorSum2 U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, weightedIndicatorSum2]
    · by_cases h2 : i = m
      · subst h2
        simp [weightedIndicatorSum2, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [weightedIndicatorSum2, hγ i this]

theorem cut_out_upper_profile_decomp (H : PiecewiseLinearInput N n a c U ω) (i : ℕ) :
    ZeroEstimates.cut2 p (upperProjectiveProfile N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (normalizedExcessProfile N n ω) q.1 q.2 • ZeroEstimates.cut2 p (complementaryLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + ZeroEstimates.cut2 p ((residualLowerProfile N n a c U (normalizedExcessProfile N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (normalizedExcessProfile N n ω) m = 0 := fun m hm => by
    funext i'
    simp [normalizedExcessProfile, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    have hs := sum_tiered_profile_eq (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => complementaryLayerProfile V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [complementaryLayerProfile])
    rw [hs]
    have hr := (residualLowerProfile_eq_excessPotential H hμ i).2
    have hMuEstimate := normalized_profile_mul_eq_excess H i hμ
    have hInvCardLeOne : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := two_mul_inv_card_lt_one N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub hInvCardLeOne]
    have hScaledValueEq : (1 - 2 * (N.card : ℝ)⁻¹) * (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) i μ : ℝ) = (positiveWeightExcess N (a - c) i μ : ℝ) := by
      rw [← coe_one_sub_two_inv_card N H.hk, ← NNReal.coe_mul, hMuEstimate]
    rw [upper_eq_half_sum_add_excess H i hμ, hr]
    unfold excessPotential
    push_cast
    linear_combination (-1 : ℝ) * hScaledValueEq
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

theorem cut_out_lower_profile_decomp (H : PiecewiseLinearInput N n a c U ω) (i : ℕ) :
    ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (normalizedExcessProfile N n ω) q.1 q.2 • ZeroEstimates.cut2 p (partialLayerProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + ZeroEstimates.cut2 p ((residualLowerProfile N n a c U (normalizedExcessProfile N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (normalizedExcessProfile N n ω) m = 0 := fun m hm => by
    funext i'
    simp [normalizedExcessProfile, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    have hs := sum_tiered_profile_eq (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => partialLayerProfile V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [partialLayerProfile])
    rw [hs]
    have e := residual_add_eq_lowerProfile H hμ i
    unfold tailProfile at e
    rw [← e]
    ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

theorem cut_out_profiles_sum_eq (H : PiecewiseLinearInput N n a c U ω) (i : ℕ) :
    ZeroEstimates.cut2 p (upperProjectiveProfile N a c i) + ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i) =
      ∑ v ∈ N, (ZeroEstimates.cut2 p (a v i) + ZeroEstimates.cut2 p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [upper_eq_half_sum_add_excess H i hμ, lower_eq_half_sum_sub_excess H i hμ]
    ring
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

end ZeroEstimates.Cone.PiecewiseExcess

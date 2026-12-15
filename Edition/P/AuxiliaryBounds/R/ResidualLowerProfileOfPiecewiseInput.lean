/- Reading edition
For piecewise linear input data, shows the excess potential is antitone and nonnegative,
equals the residual lower profile, and that this residual is a measurable decreasing
profile.
-/

module
public import P.AuxiliaryBounds.P.PiecewiseLinearConeExcess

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

theorem excessPotential_antitone_nonneg (H : PiecewiseLinearInput N n a c U ω) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) (j : ℕ) :
    excessPotential n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (positiveWeightExcess N (a - c) j μ : ℝ)) (fun j => (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ)) (j + 1) ≤ excessPotential n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (positiveWeightExcess N (a - c) j μ : ℝ)) (fun j => (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ)) j ∧
      0 ≤ excessPotential n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (positiveWeightExcess N (a - c) j μ : ℝ)) (fun j => (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ)) j := by
  have hμ1 := one_lt_of_mem_admissibleWindow H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have hScaledEqSub : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ) = positiveWeightExcess N (a - c) j μ := by
    intro j
    rw [← coe_one_sub_two_inv_card N H.hk, ← NNReal.coe_mul, normalized_profile_mul_eq_excess H j hμ]
  have hLeSumSub : ∀ j, (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := card_mul_excess_le N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := hScaledEqSub j
    have hCardNPos : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (positiveWeightExcess N (a - c) j μ : ℝ) = (N.card - 2) * (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (positiveWeightExcess N (a - c) j μ : ℝ) = 0 ∧
      (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ = 0 := by
      simp [weightedIndicatorSum2, normalizedExcessProfile, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← hScaledEqSub j, ht]
      simp
  exact excessPotential_antitone_nonneg2 n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (positiveWeightExcess N (a - c) j μ : ℝ)) (fun j => (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ)) hScaledEqSub (fun j => NNReal.coe_nonneg _) hLeSumSub
    (sum_gaps_le_sum_sums_diff N (fun v j => H.hac v j μ hμ)) hz j


theorem residualLowerProfile_eq_excessPotential (H : PiecewiseLinearInput N n a c U ω) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U (normalizedExcessProfile N n ω) m μ) ≤ lowerProjectiveProfile N a c j μ ∧
      ((residualLowerProfile N n a c U (normalizedExcessProfile N n ω)) j μ : ℝ) = excessPotential n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (positiveWeightExcess N (a - c) j μ : ℝ)) (fun j => (weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ : ℝ)) j := by
  have hr := (excessPotential_antitone_nonneg H hμ j).2
  unfold excessPotential at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U (normalizedExcessProfile N n ω) m μ) ≤ lowerProjectiveProfile N a c j μ := by
    rw [← NNReal.coe_le_coe, lower_eq_half_sum_sub_excess H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold residualLowerProfile excessPotential
  rw [NNReal.coe_sub hle, lower_eq_half_sum_sub_excess H j hμ]
  push_cast
  ring

theorem residual_add_eq_lowerProfile (H : PiecewiseLinearInput N n a c U ω) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) (j : ℕ) :
    tailProfile n U (normalizedExcessProfile N n ω) (residualLowerProfile N n a c U (normalizedExcessProfile N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (normalizedExcessProfile N n ω) j μ =
      lowerProjectiveProfile N a c j μ := by
  have hle := (residualLowerProfile_eq_excessPotential H hμ j).1
  unfold tailProfile residualLowerProfile
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U (normalizedExcessProfile N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem lowerProjectiveProfile_eq_zero_of_le (H : PiecewiseLinearInput N n a c U ω) {j : ℕ} (hj : n ≤ j) : lowerProjectiveProfile N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_apply, ha0, hc0]

theorem measurable_lowerProjectiveProfile (H : PiecewiseLinearInput N n a c U ω) (j : ℕ) : Measurable (lowerProjectiveProfile N a c j) := by
  have haMeas : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have hcMeas : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have hSubMeas : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((haMeas v).sub (hcMeas v)).coe_nnreal_real
  have hg : Measurable (positiveWeightExcess N (a - c) j) := by
    unfold positiveWeightExcess
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((hSubMeas v).min measurable_id)).sub (hSubMeas v)
  unfold lowerProjectiveProfile ZeroEstimates.cut2
  refine Measurable.indicator ?_ (measurableSet_admissibleWindow H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (haMeas v).add (hcMeas v)).sub hg).div_const _

theorem measurable_weightedIndicatorSum2 {U : ι → Set ℝ} (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (weightedIndicatorSum2 U γ m) := by
  unfold weightedIndicatorSum2
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (hUMeasurable2 i))

theorem residualLowerProfile_isDecreasing (H : PiecewiseLinearInput N n a c U ω) (hUMeasurable2 : ∀ i, MeasurableSet (U i)) :
    IsDecreasingProfile n (residualLowerProfile N n a c U (normalizedExcessProfile N n ω)) := by
  classical
  choose firstWeight hBa using fun v => (H.ha v).2.1
  choose GaloisTransferData hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (firstWeight v + GaloisTransferData v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold residualLowerProfile
    exact (measurable_lowerProjectiveProfile H j).sub ((measurable_const.mul (measurable_weightedIndicatorSum2 hUMeasurable2 _ j)).add
      (Finset.measurable_sum _ fun m _ => measurable_weightedIndicatorSum2 hUMeasurable2 _ m))
  · unfold residualLowerProfile lowerProjectiveProfile ZeroEstimates.cut2
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (hBa v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ admissibleInterval p
    · rw [← NNReal.coe_le_coe, (residualLowerProfile_eq_excessPotential H hμ (j + 1)).2, (residualLowerProfile_eq_excessPotential H hμ j).2]
      exact (excessPotential_antitone_nonneg H hμ j).1
    · have : lowerProjectiveProfile N a c (j + 1) μ = 0 := by
        simp [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
      simp [residualLowerProfile, this]
  · funext μ
    simp [residualLowerProfile, lowerProjectiveProfile_eq_zero_of_le H hj]

end ZeroEstimates.Cone.PiecewiseExcess

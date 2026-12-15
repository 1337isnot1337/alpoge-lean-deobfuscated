/- Reading edition
Proves that the weight equal to an indicator of I below level j is bounded by one,
satisfies the bounded monotone weight conditions when j ≤ n and I is measurable, and
vanishes for j = 0.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem glue_le_one (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : glue2 j I m μ ≤ 1 := by
  unfold glue2
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem glue_isBounded {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsDecreasingProfile n (glue2 j I) := by
  refine ⟨fun m => ?_, ⟨1, glue_le_one j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold glue2
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold glue2
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [glue2, ite_eq_right_iff]
    intro h
    omega

theorem glue_zero (I : Set ℝ) : glue2 0 I = 0 := by
  funext m
  simp [glue2]

end ZeroEstimates

/- Reading edition
Combines measurability and perturbation estimates for interlaced profiles to control two
derived profile distances and a correction integral, then establishes a quadratic integral
identity.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles
public import P.ZeroEstimates.I.IdentityScoreAndLimitSlopeFixedPoints
public import P.AuxiliaryBounds.C.ConeProfileExcessEstimates
public import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.InterlacedProfileEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.Cone.ProfileExcess

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem measurableSet_admissibleWindow2 : MeasurableSet (admissibleInterval p) := by
  unfold AuxiliaryTheory.CoordinateModels.admissibleInterval
  exact measurableSet_Ioo

theorem abs_sub_tsub_le_add (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem abs_sub_sq_le_mul {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem sum_le_card_mul {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem continuous_limit_density (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => limitDensity N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (limitDensity_lipschitz N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem measurable_weight_aggregate {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (scaledNormalizedWeight N d m) := by
  unfold scaledNormalizedWeight
  exact measurable_real_toNNReal.mul ((continuous_limit_density N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem scaled_aggregate_le_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (scaledNormalizedWeight N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold scaledNormalizedWeight
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (limitDensity_le_sum N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem abs_scaled_aggregate_sub_le_sum (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(scaledNormalizedWeight N d' m μ : ℝ) - scaledNormalizedWeight N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold scaledNormalizedWeight
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (limitDensity_lipschitz N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem upper_profile_eq_on_window (m : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (upperProjectiveProfile N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + positiveWeightExcess N (a - c) m μ) / 2 := by
  simp only [upperProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem lower_profile_eq_on_window (m : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (lowerProjectiveProfile N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - positiveWeightExcess N (a - c) m μ) 0 / 2 := by
  simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem integrable_on_of_bound {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ admissibleInterval p, |f μ| ≤ C) :
    IntegrableOn f (admissibleInterval p) (logMeasure p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_admissibleWindow2 fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem sum_upper_bound (ha : ∀ v, IsDecreasingProfile n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose firstWeight hBa using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (firstWeight v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (hBa v m μ)⟩

theorem sum_tsub_le_sum_left (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem integrableOn_sq_difference (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2 - (positiveWeightExcess N (a - c) m μ : ℝ) ^ 2) (admissibleInterval p) (logMeasure p) := by
  obtain ⟨B, -, hB⟩ := sum_upper_bound (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine integrable_on_of_bound (((measurable_weight_aggregate hd).coe_nnreal_real.pow_const 2).sub
    ((measurable_weight_difference_aggregate ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := pos_of_mem_admissible_window hμ
  have hs := (scaled_aggregate_le_sum (N := N) (a - c) m μ).trans ((sum_tsub_le_sum_left m μ).trans (hB m μ))
  have hi := (excess_le_sum (N := N) (a - c) m h0.le).trans ((sum_tsub_le_sum_left m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (scaledNormalizedWeight N (a - c) m μ)
  have hWeightNonneg := NNReal.coe_nonneg (positiveWeightExcess N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem sq_le_four_mul_sq_mul_delta {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem subspaceDistSq_le_of_pointwise {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ admissibleInterval p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    logDistanceSq2 p n X' X ≤ n * (C * (logMeasure p).real Set.univ) := by
  unfold logDistanceSq2
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold weightDistSq
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, hC]

theorem window_self_pairing_eq_integral_sq (f : ℝ → ℝ≥0) : weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p f) = ∫ μ in admissibleInterval p, (f μ : ℝ) ^ 2 ∂logMeasure p := by
  unfold weightInner ZeroEstimates.cut2
  rw [← integral_indicator measurableSet_admissibleWindow2]
  congr 1
  funext μ
  by_cases h : μ ∈ admissibleInterval p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem mix_lipschitz_stability (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, IsDecreasingProfile n (a' v)) →
      (∀ v, IsDecreasingProfile n (c' v)) → (∀ v i, ∀ μ ∈ admissibleInterval p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ admissibleInterval p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |integratedSquareDifference p n N a' c' - integratedSquareDifference p n N a c| ≤ K * δ ∧
        logDistanceSq2 p n (upperProjectiveProfile N a' c') (upperProjectiveProfile N a c) ≤ K * δ ∧ logDistanceSq2 p n (lowerProjectiveProfile N a' c') (lowerProjectiveProfile N a c) ≤ K * δ := by
  obtain ⟨sumBound, hSumBoundNonneg, hBs⟩ := sum_upper_bound (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((logMeasure p).restrict (admissibleInterval p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (logMeasure p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * sumBound + N.card) * ((logMeasure p).restrict (admissibleInterval p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (logMeasure p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ hPerturbation
  have hK1 : 0 ≤ 2 * n * N.card * (2 * sumBound + N.card) * ((logMeasure p).restrict (admissibleInterval p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (logMeasure p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have hSumAbsDiffLe : ∀ m, ∀ μ ∈ admissibleInterval p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => sum_le_card_mul fun v _ => by
      obtain ⟨h1, h2⟩ := hPerturbation v m μ hμ
      rw [hsub, hsub]
      refine (abs_sub_tsub_le_add _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ admissibleInterval p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_card_mul fun v _ => ?_)
    obtain ⟨h1, h2⟩ := hPerturbation v m μ hμ
    have hFirstAbsBounds := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [hFirstAbsBounds.1, hFirstAbsBounds.2, h2'.1, h2'.2]
  have hFirstWeightDiffLe : ∀ m, ∀ μ ∈ admissibleInterval p, |(positiveWeightExcess N (a' - c') m μ : ℝ) - positiveWeightExcess N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (abs_excess_sub_le_sum _ _ m m μ).trans (hSumAbsDiffLe m μ hμ)
  have hSecondWeightDiffLe : ∀ m, ∀ μ ∈ admissibleInterval p, |(scaledNormalizedWeight N (a' - c') m μ : ℝ) - scaledNormalizedWeight N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (abs_scaled_aggregate_sub_le_sum _ _ m μ).trans (hSumAbsDiffLe m μ hμ)
  have hPerturbedSumLe : ∀ m, ∀ μ ∈ admissibleInterval p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ sumBound + N.card := fun m μ hμ => by
    refine (sum_tsub_le_sum_left m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (hPerturbation v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ admissibleInterval p, |((scaledNormalizedWeight N (a' - c') m μ : ℝ) ^ 2 - (positiveWeightExcess N (a' - c') m μ : ℝ) ^ 2) -
      ((scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2 - (positiveWeightExcess N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * sumBound + N.card)) := fun m μ hμ => by
    have h0 := (pos_of_mem_admissible_window hμ).le
    have hOriginalSumLe := (sum_tsub_le_sum_left (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := abs_sub_sq_le_mul (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (hSecondWeightDiffLe m μ hμ)
      (add_le_add ((scaled_aggregate_le_sum _ m μ).trans (hPerturbedSumLe m μ hμ)) ((scaled_aggregate_le_sum _ m μ).trans hOriginalSumLe))
    have e2 := abs_sub_sq_le_mul (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (hFirstWeightDiffLe m μ hμ)
      (add_le_add ((excess_le_sum _ m h0).trans (hPerturbedSumLe m μ hμ)) ((excess_le_sum _ m h0).trans hOriginalSumLe))
    have hFirstErrorBounds := abs_le.mp e1
    have hSecondErrorBounds := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [hFirstErrorBounds.1, hFirstErrorBounds.2, hSecondErrorBounds.1, hSecondErrorBounds.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold integratedSquareDifference
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in admissibleInterval p, ((scaledNormalizedWeight N (a' - c') m μ : ℝ) ^ 2 - (positiveWeightExcess N (a' - c') m μ : ℝ) ^ 2) ∂logMeasure p) -
          ∫ μ in admissibleInterval p, ((scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2 - (positiveWeightExcess N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p| ≤
        2 * (N.card * (2 * δ) * (2 * sumBound + N.card)) * ((logMeasure p).restrict (admissibleInterval p)).real Set.univ := fun m _ => by
      rw [← integral_sub (integrableOn_sq_difference ha' hc' m) (integrableOn_sq_difference ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurableSet_admissibleWindow2
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (subspaceDistSq_le_of_pointwise (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      sq_le_four_mul_sq_mul_delta hk hδ hδ1 ?_).trans ?_
    · rw [upper_profile_eq_on_window m hμ, upper_profile_eq_on_window m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (hFirstWeightDiffLe m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (subspaceDistSq_le_of_pointwise (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      sq_le_four_mul_sq_mul_delta hk hδ hδ1 ?_).trans ?_
    · rw [lower_profile_eq_on_window m hμ, lower_profile_eq_on_window m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (hFirstWeightDiffLe m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem mix_energy_identity (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    blockMinGram p n (upperProjectiveProfile N a c) (upperProjectiveProfile N a c) + blockMinGram p n (lowerProjectiveProfile N a c) (lowerProjectiveProfile N a c) + integratedSquareDifference p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p := by
  obtain ⟨firstWeight, -, hBa⟩ := sum_upper_bound (N := N) ha
  obtain ⟨cSumBound, -, hBc⟩ := sum_upper_bound (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ firstWeight + cSumBound := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (hBa m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ admissibleInterval p, (positiveWeightExcess N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (excess_sub_le_sum_add (N := N) (a := a) (c := c) m (pos_of_mem_admissible_window hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ admissibleInterval p, (lowerProjectiveProfile N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - positiveWeightExcess N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [lower_profile_eq_on_window m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have hSumMeasurable : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have hFirstMeasurable : ∀ m, Measurable (upperProjectiveProfile N a c m) := fun m => by
    simp only [upperProjectiveProfile, ZeroEstimates.cut2]
    exact (((hSumMeasurable m).add (measurable_weight_difference_aggregate ha hc m)).div_const 2).indicator measurableSet_admissibleWindow2
  have hSecondMeasurable : ∀ m, Measurable (lowerProjectiveProfile N a c m) := fun m => by
    simp only [lowerProjectiveProfile, ZeroEstimates.cut2]
    exact (((hSumMeasurable m).sub (measurable_weight_difference_aggregate ha hc m)).div_const 2).indicator measurableSet_admissibleWindow2
  have hFirstSqIntegrableOn : ∀ m, IntegrableOn (fun μ => (upperProjectiveProfile N a c m μ : ℝ) ^ 2) (admissibleInterval p) (logMeasure p) := fun m =>
    integrable_on_of_bound ((hFirstMeasurable m).coe_nnreal_real.pow_const 2) ((firstWeight + cSumBound) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), upper_profile_eq_on_window m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (positiveWeightExcess N (a - c) m μ)
      nlinarith
  have hSecondSqIntegrableOn : ∀ m, IntegrableOn (fun μ => (lowerProjectiveProfile N a c m μ : ℝ) ^ 2) (admissibleInterval p) (logMeasure p) := fun m =>
    integrable_on_of_bound ((hSecondMeasurable m).coe_nnreal_real.pow_const 2) ((firstWeight + cSumBound) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (positiveWeightExcess N (a - c) m μ)
      nlinarith
  simp only [blockMinGram, integratedSquareDifference, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (upperProjectiveProfile N a c m μ : ℝ) ^ 2 + (lowerProjectiveProfile N a c m μ : ℝ) ^ 2) (admissibleInterval p) (logMeasure p) :=
    (hFirstSqIntegrableOn m).add (hSecondSqIntegrableOn m)
  rw [window_self_pairing_eq_integral_sq, window_self_pairing_eq_integral_sq, ← integral_const_mul, ← integral_add (hFirstSqIntegrableOn m) (hSecondSqIntegrableOn m),
    ← integral_add hAC ((integrableOn_sq_difference ha hc m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_admissibleWindow2 fun μ hμ => ?_
  rw [upper_profile_eq_on_window m hμ, hC m μ hμ]
  ring

end ZeroEstimates.Cone.InterlacedProfileEstimates

/- Reading edition
Uses disjoint exponential grid intervals and depth bounds to establish decreasing profile
properties for truncated tower differences and transformed weighted threshold sums.
-/

module
public import P.AuxiliaryBounds.T.ThresholdLeavesFromProfileApproximation
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties
public import P.ZeroEstimates.A.AntitoneIntegralSumBounds
public import P.ZeroEstimates.C.ClippedAffineLeafMeasurability
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.T.ThresholdIterationProfiles
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.RectangleRepresentation ZeroEstimates.BandIndicatorLemmas

theorem ExtendedGridPoint.eq_of_mem_both_intervals (g : ExtendedGridPoint) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.windowBand i) (hj : μ ∈ g.windowBand j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.windowBand i → μ ∈ g.windowBand j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.eta_pos.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos.le
    simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem ExtendedGridPoint.beta_lt_of_mem_grid_interval (g : ExtendedGridPoint) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.windowBand i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.eta_pos.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.beta_pos.le (Real.one_le_exp h0)
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem ExtendedGridPoint.le_grid_endpoint_of_mem_of_lt (g : ExtendedGridPoint) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.windowBand i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.eta_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos.le
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace TowerConstants2
variable {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L)

theorem truncatedDifferenceProfile_le_one2 (j d : ℕ) (μ : ℝ) : t.truncatedDifferenceProfile j d μ ≤ 1 := by
  unfold TowerConstants2.truncatedDifferenceProfile
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.windowBand i
  · obtain ⟨i₀, hi₀, hMuMem⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, hMuMem]
      · exact zero_le_one
    · intro b _ hbNeIdx
      have hb : μ ∉ g.windowBand b := fun h => hbNeIdx (g.eq_of_mem_both_intervals h hMuMem)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem tower_difference_le_depth (i : ℕ) : t.tensorPowBinomTerm i ≤ t.n := by
  unfold TowerConstants2.tensorPowBinomTerm TowerConstants2.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem truncatedDifferenceProfile_decreasing (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : IsDecreasingProfile n (t.truncatedDifferenceProfile j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.truncatedDifferenceProfile_le_one2 j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold TowerConstants2.truncatedDifferenceProfile
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.tensorPowBinomTerm i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold ExtendedGridPoint.windowBand; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold TowerConstants2.truncatedDifferenceProfile
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.tensorPowBinomTerm i
    · have h2 : d < t.tensorPowBinomTerm i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [TowerConstants2.truncatedDifferenceProfile, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.tensorPowBinomTerm i := by have := t.tower_difference_le_depth i; omega
    simp [this]

end TowerConstants2

theorem composite_le_of_four_le {m : ℕ} (hm : 4 ≤ m) : rectangleScale (blockParam m) ≤ m := by
  unfold rectangleScale blockParam
  omega

theorem weightedThresholdSum_eq_zero_of_ge {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (hVarPos : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : weightedThresholdSum m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact weightedThreshold_eq_zero_of_small hVarPos hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr hVarPos)
    have hw : (rectangleScale (blockParam m) : ℝ) ≤ m := by exact_mod_cast composite_le_of_four_le hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have hFourLeM : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hLeI : (rectangleScale (blockParam m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := weightedIterateProfile_zero_of_index_ge hμ0 hLeI
    have h1 := weightedThreshold_le_sum m k hVarPos hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (weightedThreshold_nonneg m k wd r μ i)

theorem threshold_leaf_profile_decreasing {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (hVarPos : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    IsDecreasingProfile (2 * m) fun i μ => (clippedAffineRamp A a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal := by
  have hPos : 0 < profileHeightBound (blockParam m) := AntitoneIntegralBounds.log_scale_factor_pos (by unfold blockParam; omega)
  apply isDecreasingProfile_toNNReal (g := fun μ i => clippedAffineRamp A a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))) (C := 1)
  · intro i
    exact measurable_left_leaf_comp A a ((weightedThreshold_measurable m k wd r i).div_const _)
  · intro i μ
    exact sampleExp_eq_zero_of_far A a _
  · intro μ i
    have h := weightedThreshold_antitone m k wd r μ (Nat.le_succ i)
    have h' : weightedThresholdSum m k wd r μ (i + 1) / profileHeightBound (blockParam m) ≤
        weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m) := div_le_div_of_nonneg_right h hPos.le
    unfold clippedAffineRamp
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [weightedThresholdSum_eq_zero_of_ge (by omega) hVarPos hr hk hi, zero_div, leftLeaf_zero]

theorem single_layer_leaf_profile_decreasing (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsDecreasingProfile 1 (singleLayerProfile fun μ => (clippedAffineRamp A α (φ μ)).toNNReal) :=
  isDecreasingProfile_singleLayer (measurable_left_leaf_comp A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using sampleExp_eq_zero_of_far A α (φ μ)⟩

section HasLabelSymmetry
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end HasLabelSymmetry

end ZeroEstimates

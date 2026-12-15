/- Reading edition
Defines a profile capped at one combining tower, window, and term contributions, and
proves measurability, unit bounds, decreasing-profile membership, and vanishing outside a
range of μ.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.AuxiliaryBounds.I.InnerOuterLogWindows
public import P.AuxiliaryBounds.D.DecreasingTowerAndThresholdProfiles
public import P.AuxiliaryBounds.B.BandIndicatorProfileIdentities
public import P.ZeroEstimates.L.LogarithmicMollifierWindowEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates

open ZeroEstimates.RectangleRepresentation ZeroEstimates.BandIndicatorLemmas

def cappedTowerProfile {g : ExtendedGridPoint} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (weightFn3 : ℝ → ℝ) (t : TowerConstants2 g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((clippedAffineRamp A a (weightedThresholdSum m k wd r μ d / profileHeightBound (blockParam m))).toNNReal +
    singleLayerProfile (fun ν => (clippedAffineRamp A (A - 1 - α) (weightFn3 ν)).toNNReal) d μ + t.truncatedDifferenceProfile L d μ)

theorem measurable_innerWindow (g : ExtendedGridPoint) (L m : ℕ) (ℓ wd : ℝ) : Measurable (innerWindow g L m ℓ wd) :=
  measurable_logWindowWeight _ _ _ _ _ _

theorem weightBound_of_one_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : IsLocalizedCutoff (1 / 20) (smoothBump (200 * ℓ) (1 / 20)) :=
  iteratedBump_isRadialMollifier (by norm_num) (by norm_num) (by linarith)

theorem inv_pow_forty_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hMPowFortyLower2 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hMPowFortyLower2

theorem innerWindow_mem_unit {g : ExtendedGridPoint} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ innerWindow g L m ℓ wd μ ∧ innerWindow g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := inv_pow_forty_bounds hm
  unfold innerWindow logWindowBetween logWindowWeight
  split_ifs
  · exact Set.mem_Icc.mp (normalized_window_mem_unit_interval (weightBound_of_one_le hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem innerWindow_eq_zero_of_large {g : ExtendedGridPoint} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (hVarPos : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : innerWindow g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := inv_pow_forty_bounds hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 hVarPos
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.scaledLevel2 L / 2 := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    have := g.beta_pos
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hPowFortyLower : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have hLogDiff : Real.log (μ / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have hLogTwoLt : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have hLogTwo := Real.log_two_gt_d9
  have hMulLt := mul_lt_mul_of_pos_right (lt_trans hLogTwo hLogTwoLt) hP
  have hρ : (windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold windowRadius
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold innerWindow logWindowBetween logWindowWeight logCutIndex
  rw [if_pos hμ0]
  refine normalized_window_zero_outside (weightBound_of_one_le hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have hTLt := (Set.mem_Ico.mp ht).2
  have hfl : ((windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, hLogDiff]
    push_cast
    linarith
  have hFloorLe := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at hFloorLe
  omega

theorem RegimeParams.log_width_le {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.scaledLevel2 L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.hBaseBound9
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.hMPowLe3
  have hThreeLeW : 1 ≤ g.levelScale2 L := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hThreeLeW)) hR.hSPowLeBeta2
  have hj : 1 ≤ g.scaledLevel2 L := one_le_mul_of_one_le_of_one_le hβ hThreeLeW
  have hVarPos : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.hLowerLe
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) hVarPos
  have hMulLeFour : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.scaledLevel2 L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) hMulLeFour)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.hPowFourLe) hR.hLogLeBound
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.hKappaBound10; omega)) hR.hEllSqBound
  linarith

theorem isDecreasingProfile_min_one_add {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b)
    (hc : IsDecreasingProfile n c) : IsDecreasingProfile n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

theorem cappedTowerProfile_le_one (m A k : ℕ) (wd r : ℝ) (weightFn3 : ℝ → ℝ) (t : TowerConstants2 g L) (α a d : ℕ) (μ : ℝ) :
    cappedTowerProfile m A k wd r weightFn3 t α a d μ ≤ 1 :=
  min_le_left _ _

theorem isDecreasingProfile_cappedTower (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) (cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a) := by
  have hr := hT.hRadiusMem α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := threshold_leaf_profile_decreasing hT.m_ge hT.hWdPos2 hr0 hT.k_pos (2 ^ h) a
  have h2' := single_layer_leaf_profile_decreasing (2 ^ h) (2 ^ h - 1 - α) (measurable_innerWindow g L m ℓ wd)
  have h2 : IsDecreasingProfile (2 * m)
      (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (tilingTower hT α a α.isLt).n ≤ 2 * m := by
    rw [tower_apply_zero hT α.isLt a]
    exact initialLevel_le_two_mul_m hT a a.isLt
  have h3 := TowerConstants2.truncatedDifferenceProfile_decreasing (t := tilingTower hT α a α.isLt) L hn
  exact isDecreasingProfile_min_one_add h1 h2 h3

theorem cappedTowerProfile_eq_zero_outside (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.hRadiusMem α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hVarPos := hT.hWdPos2
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hMSqGe : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.beta_pos
  have hThreeLeW := hR.hKMSqLe
  have hj : g.scaledLevel2 L = g.β * g.levelScale2 L := rfl
  have hRadiusPos : 0 < g.scaledLevel2 L := by
    rw [hj]
    unfold ExtendedGridPoint.levelScale2
    positivity
  have hRadiusLeWd : g.scaledLevel2 L ≤ wd :=
    le_trans (le_mul_of_one_le_right hRadiusPos.le (one_le_pow₀ hm1)) hR.hLowerLe
  have hWdLeSq : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left hVarPos.le hMSqGe
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) hVarPos.le)
    nlinarith
  have hX : weightedThresholdSum m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply weightedThreshold_eq_zero_of_small hVarPos hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left hMSqGe (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.levelScale2 L := mul_le_mul_of_nonneg_left hThreeLeW hβ.le
          _ ≤ wd := hj ▸ hRadiusLeWd
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have hMulLeRight := mul_le_mul_of_nonneg_right hr.1 hVarPos.le
      have hKBetaNonneg : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := weightedThreshold_le_sum m k hVarPos hr0 μ d
      have hw : (rectangleScale (blockParam m) : ℝ) ≤ m := by
        exact_mod_cast composite_le_of_four_le (by have := hT.m_ge; omega)
      rw [weightedIterateProfile_zero_of_mu_ge ?_ d] at h0
      · exact le_antisymm h0 (weightedThreshold_nonneg _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 hVarPos)]
        have : (rectangleScale (blockParam m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 hVarPos.le) (by positivity) (by positivity)
        nlinarith
  have hY : singleLayerProfile (fun ν => (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : innerWindow g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.levelScale2 L := le_trans (by nlinarith) hThreeLeW
        rw [hj]
        nlinarith
      · exact innerWindow_eq_zero_of_large (by have := hT.m_ge; omega) (by linarith [hR.hBaseBound9]) hVarPos (by linarith)
    simp only [singleLayerProfile]
    split_ifs <;> simp [hφ, leftLeaf_zero]
  have hEvalZero : (tilingTower hT α a α.isLt).truncatedDifferenceProfile L d μ = 0 := by
    unfold TowerConstants2.truncatedDifferenceProfile
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.beta_lt_of_mem_grid_interval hmem) (not_lt.mpr hμ)
      · have h1 := g.le_grid_endpoint_of_mem_of_lt (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.scaledLevel2 L := rfl
        linarith
    · rfl
  unfold cappedTowerProfile
  rw [hX, hY, hEvalZero]
  simp [leftLeaf_zero]

end

end ZeroEstimates

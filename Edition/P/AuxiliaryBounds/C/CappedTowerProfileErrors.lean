/- Reading edition
Compares the capped tower profile with the truncated difference profile of the tiling
tower. They agree below the scaled level, and above it the squared error is controlled by
explicit indicator differences.
-/

module
public import P.AuxiliaryBounds.C.CappedTowerProfileProperties
public import P.AuxiliaryBounds.T.TilingTowerProfileFacts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

open ZeroEstimates.RectangleRepresentation LevelCounting TilingTowerConstruction
open scoped NNReal

section
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

theorem cappedTowerProfile_eq_of_le_level (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.scaledLevel2 L) :
    cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a d μ =
      (tilingTower hT α a α.isLt).truncatedDifferenceProfile (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hVarPos := hT.hWdPos2
  have hr := hT.hRadiusMem α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have hPos22 := blockLogScale_pos hm
  have hj : g.scaledLevel2 L = g.β * Real.exp (L * g.η) := rfl
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hTwelveLeM : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.hMWdLe
  have hRatioLeThird : r α * wd / (2 * k) ≤ g.scaledLevel2 L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 hVarPos.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [cappedTowerProfile_eq_zero_outside hR hT hE α a d (Or.inl hμβ),
      truncatedDifference_of_not_mem _ (fun i _ => not_mem_layer_of_le_beta hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := exists_layer_mem hμβ (by rw [← hj]; exact hμ)
  have hEvalEqIte : (tilingTower hT α a α.isLt).truncatedDifferenceProfile L d μ =
      if d < (tilingTower hT α a α.isLt).tensorPowBinomTerm i₀ then 1 else 0 := truncatedDifference_of_mem _ hmem hi₀
  rw [truncatedDifference_of_mem _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold cappedTowerProfile
  rw [hEvalEqIte, singleLayerProfile_eq]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := weightedThreshold_eq_zero_of_small (m := m) hVarPos hr0 hk hμs d
    have hφ : innerWindow g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans hRatioLeThird)
    rw [hW, hφ, zero_div, leftLeaf_zero2, leftLeaf_zero2, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 hVarPos)]
    linarith
  have htop : tA α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (tA α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ tA α by omega)) g.eta_pos.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.hKMSqLe
    unfold ExtendedGridPoint.levelScale2 at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have hMuPos : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have hScaledH5Le := mul_le_mul_of_nonneg_left h5 hMuPos.le
    have hMulFourMSqLt := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [tower_level_eq_flat hT α.isLt hi₀ htop]
  by_cases hd : d < initialLevel m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ initialLevel m (2 ^ h) k a := by unfold initialLevel importedProjectiveLevelBound; omega
    have hPowDvdPow : d ≠ 0 := by omega
    have hM : weightedIterateProfile (blockParam m) (μ / (r α * wd)) d ≤ heightGridLevel (blockParam m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := lt_count_of_lt (two_le_blockParam2 hm) (threshold_nonneg3 hm _ _)
        (div_pos hμ0 (mul_pos hr0 hVarPos)) hc
      have h2 : importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) a) (μ / (r α * wd)) ≤
          importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        level_bound_antitone _ _ hy
      unfold initialLevel at hd
      omega
    rw [if_neg hPowDvdPow, add_zero,
      leftLeaf_eq_zero_of_le hA hPos22 ((weightedThreshold_le_sum m k hVarPos hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem cappedTowerProfile_sq_err_zero_le (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.scaledLevel2 L < μ) :
    ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a 0 μ : ℝ) -
        ((tilingTower hT α a α.isLt).truncatedDifferenceProfile (iA α) 0 μ : ℝ)) ^ 2 ≤
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hVarPos := hT.hWdPos2
  have hr := hT.hRadiusMem α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos
  have hti := hT.tiles α α.isLt
  have hj : g.scaledLevel2 L = g.β * Real.exp (L * g.η) := rfl
  have hBetaLt5 : g.β < g.scaledLevel2 L := by
    have hL : (0 : ℝ) < L := by have := hT.hLBound10; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.eta_pos
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hCoeffZero23 : (tilingTower hT α a α.isLt).truncatedDifferenceProfile L 0 μ = 0 :=
    truncatedDifference_of_not_mem _ (fun i hi => not_mem_layer_of_large hi (by rw [← hj]; exact hμ))
  have hlo := leftLeaf_mem_unit (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ)
  have hEval22 := leftLeaf_mem_unit (2 ^ h) a (weightedThresholdSum m k wd (r α) μ 0 / profileHeightBound (blockParam m))
  have hs : (cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ 0 / profileHeightBound (blockParam m)) +
        clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ)) := by
    unfold cappedTowerProfile
    rw [singleLayerProfile_eq, if_pos rfl, hCoeffZero23, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ hEval22.1]
  rw [hs]
  by_cases hNotMem25 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := exists_layer_mem (hBetaLt5.trans hμ) hNotMem25
    have hLLeI2 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact not_mem_layer_of_large hc (by rw [← hj]; exact hμ) hmem
    have htop := top_index_le_add hR hT α.isLt hLLeI2
    have hLtTerm : i₀ < tA α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold importedProjectiveLevelBound
      omega
    rw [truncatedDifference_of_mem _ hmem hi₀, tower_level_eq_imported hT α.isLt hLLeI2 hLtTerm htop, if_pos hpos,
      if_pos hNotMem25, NNReal.coe_one]
    have e1 : clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ) ≤
        min 1 (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ 0 / profileHeightBound (blockParam m)) +
          clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [hEval22.1])
    have e2 := min_le_left (1 : ℝ) (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ 0 / profileHeightBound (blockParam m)) +
          clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ))
    nlinarith
  · push Not at hNotMem25
    rw [truncatedDifference_of_not_mem _ (fun i hi => not_mem_layer_of_large hi hNotMem25), if_neg (not_le.mpr hNotMem25),
      profile_zero_beyond_top hT α.isLt hNotMem25 0, zero_div, leftLeaf_zero2, zero_add, min_eq_right hlo.2]
    simp

theorem cappedTowerProfile_sq_err_pos_le (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.scaledLevel2 L < μ) :
    ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a d μ : ℝ) -
        ((tilingTower hT α a α.isLt).truncatedDifferenceProfile (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < aboveThresholdCount (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < aboveThresholdCount (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.windowBand i).indicator 1 μ *
          ((if d < aboveThresholdCount (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < aboveThresholdCount (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hVarPos := hT.hWdPos2
  have hr := hT.hRadiusMem α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos
  have hti := hT.tiles α α.isLt
  have hj : g.scaledLevel2 L = g.β * Real.exp (L * g.η) := rfl
  have hBetaLt5 : g.β < g.scaledLevel2 L := by
    have hL : (0 : ℝ) < L := by have := hT.hLBound10; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.eta_pos
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have hPos22 := blockLogScale_pos hm
  have hB := two_le_blockParam2 hm
  have hPowDvdPow : d ≠ 0 := by omega
  have hj0 : 0 < g.scaledLevel2 L := hβ.trans hBetaLt5
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 hVarPos
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hCoeffZero23 : (tilingTower hT α a α.isLt).truncatedDifferenceProfile L d μ = 0 :=
    truncatedDifference_of_not_mem _ (fun i hi => not_mem_layer_of_large hi (by rw [← hj]; exact hμ))
  have hW := weightedThreshold_eq_of_large (m := m) (k := k) hVarPos hr0 hr.2 hR.hMWdLe hμ.le d
  have hEval22 := leftLeaf_mem_unit (2 ^ h) a (weightedIterateProfile (blockParam m) (μ / (r α * wd)) d / profileHeightBound (blockParam m))
  have hs : (cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) (tilingTower hT α a α.isLt) α a d μ : ℝ) =
      clippedAffineRamp (2 ^ h) a (weightedIterateProfile (blockParam m) (μ / (r α * wd)) d / profileHeightBound (blockParam m)) := by
    unfold cappedTowerProfile
    rw [singleLayerProfile_eq, if_neg hPowDvdPow, hCoeffZero23, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr hEval22.2), Real.coe_toNNReal _ hEval22.1]
  rw [hs]
  by_cases hNotMem25 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := exists_layer_mem (hBetaLt5.trans hμ) hNotMem25
    have hLLeI2 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact not_mem_layer_of_large hc (by rw [← hj]; exact hμ) hmem
    have htop := top_index_le_add hR hT α.isLt hLLeI2
    have hLtTerm : i₀ < tA α := lt_of_lt_of_le hi₀ hti.2.1
    rw [truncatedDifference_of_mem _ hmem hi₀, tower_level_eq_imported hT α.isLt hLLeI2 hLtTerm htop, if_pos hNotMem25, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨hLLeI2, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (window_index_unique2 h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have hExpRatioPos : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := threshold_nonneg3 hm (2 ^ h) a
    have hc1 := threshold_nonneg3 hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := threshold_mono4 hm (2 ^ h) a
    have hIffC0Y := lt_levelBound_iff hB hc0 hy hd
    have hIffC1Y := lt_levelBound_iff hB hc1 hy hd
    have hIffC1Yi := lt_levelBound_iff hB hc1 hyi hd
    have hIffC1Alt := lt_levelBound_iff hB hc1 hExpRatioPos hd
    have eL := lt_importedBound_iff (B := blockParam m) (c := heightGridLevel (blockParam m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have hEvalLeAtExp : weightedIterateProfile (blockParam m) (μ / (r α * wd)) d ≤
        weightedIterateProfile (blockParam m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      weightedIterateProfile_antitone_mu _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : weightedIterateProfile (blockParam m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        weightedIterateProfile (blockParam m) (μ / (r α * wd)) d :=
      weightedIterateProfile_antitone_mu _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : heightGridLevel (blockParam m) (2 ^ h) ((a : ℕ) + 1) < weightedIterateProfile (blockParam m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have hQLtUpper := lt_of_lt_of_le hQ hEvalLeAtExp
      rw [if_pos (eL.mpr (hIffC1Yi.mpr hQLtUpper)), if_pos (hIffC1Yi.mpr hQLtUpper), if_pos (hIffC0Y.mpr hP), if_pos (hIffC1Y.mpr hQ),
        leftLeaf_eq_one_of_ge hA hPos22 hQ.le]
      split_ifs <;> norm_num
    · have hNotLt : ¬ heightGridLevel (blockParam m) (2 ^ h) ((a : ℕ) + 1) <
          weightedIterateProfile (blockParam m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt hIffC1Y.mp hQ), if_neg (mt hIffC1Alt.mp hNotLt)]
      by_cases hQLtUpper : heightGridLevel (blockParam m) (2 ^ h) ((a : ℕ) + 1) <
          weightedIterateProfile (blockParam m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (hIffC1Yi.mpr hQLtUpper)), if_pos (hIffC1Yi.mpr hQLtUpper)]
        by_cases hP : heightGridLevel (blockParam m) (2 ^ h) a < weightedIterateProfile (blockParam m) (μ / (r α * wd)) d
        · rw [if_pos (hIffC0Y.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [hEval22.1, hEval22.2]
        · rw [if_neg (mt hIffC0Y.mp hP), leftLeaf_eq_zero_of_le hA hPos22 (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => hQLtUpper (hIffC1Yi.mp (eL.mp h'))), if_neg (mt hIffC1Yi.mp hQLtUpper)]
        by_cases hP : heightGridLevel (blockParam m) (2 ^ h) a < weightedIterateProfile (blockParam m) (μ / (r α * wd)) d
        · rw [if_pos (hIffC0Y.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [hEval22.1, hEval22.2]
        · rw [if_neg (mt hIffC0Y.mp hP), leftLeaf_eq_zero_of_le hA hPos22 (not_lt.mp hP)]
          simp
  · push Not at hNotMem25
    rw [truncatedDifference_of_not_mem _ (fun i hi => not_mem_layer_of_large hi hNotMem25), if_neg (not_le.mpr hNotMem25),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, profile_zero_beyond_top hT α.isLt hNotMem25 d, zero_div, leftLeaf_zero2]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (not_mem_layer_of_large (Finset.mem_Ico.mp hi).2 hNotMem25), zero_mul]

end

end ZeroEstimates

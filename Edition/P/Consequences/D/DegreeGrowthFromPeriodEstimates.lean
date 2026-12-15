/- Reading edition
Combines logarithmic period multiplier growth, Petersson estimates and a period covolume
lower bound to derive a degree estimate for positive error exponents.
-/

module
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem invariant_size_pos_of_discr_ne_zero3 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < invariantSize (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have h6 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have slotLabels : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have hPowerLower2 : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm h6 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [slotLabels, hPowerLower2, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem log_sq_le_delta_power (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hTwoM2 : (0 : ℝ) ≤ 2 * M := by positivity
  have hLogNonneg : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div hTwoM2 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hLogNonneg hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast hTwoM2]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem period_covolume_pos_and_inv_le2 (hA : PeriodCovolumeLowerBound) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : IsCompatiblePeriodPair W L) (hS : 0 < invariantSize W) :
    0 < periodCovolume L ∧ (periodCovolume L)⁻¹ ≤ 2 * invariantSize W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have hLow4 : 0 < (1 / 2) * (invariantSize W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hCovolumePos2 : 0 < periodCovolume L := hLow4.trans_le h
  refine ⟨hCovolumePos2, ?_⟩
  rw [inv_le_comm₀ hCovolumePos2 (by positivity)]
  calc (2 * invariantSize W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (invariantSize W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ periodCovolume L := h

theorem degree_growth_of_periods_and_petersson : PeriodDenominatorReduction := by
  intro hIntegralScale hCoeff hPeriodMultiplier hScoreBound hCuspFormSize hCases4 δ hδ
  obtain ⟨fiberTranslationCentralizer, hCBound2⟩ := hPeriodMultiplier
  obtain ⟨tailComplementSum, hDegZero⟩ := hCuspFormSize (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (fiberTranslationCentralizer ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max tailComplementSum 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, hMin2, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : satisfiesWeierstrassRecurrence W a := hIntegralScale W hΔ hMin2
  obtain ⟨c, hc1, hcle, hper⟩ := hCBound2 W L M f a hΔ hL hM ha hf
  have hA7 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, hDBound2⟩ := hScoreBound M f a c L hM hc1 hA7 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := invariant_size_pos_of_discr_ne_zero3 W hΔ
  obtain ⟨hCovolumePos2, hinv⟩ := period_covolume_pos_and_inv_le2 hCases4 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hcBound3 : (c : ℝ) ^ 2 ≤ fiberTranslationCentralizer ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (fiberTranslationCentralizer * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = fiberTranslationCentralizer ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_sq_le_delta_power δ hδ M hM) (sq_nonneg _)
  have hP : peterssonNormSquared f ≤ max tailComplementSum 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (hDegZero M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ peterssonNormSquared f := by
    unfold peterssonNormSquared
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have hRpowNonneg3 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add hMPos]; ring_nf
  have hDegreeBound20 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f * (periodCovolume L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hCovolumePos2]
    exact hDBound2
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f * (periodCovolume L)⁻¹ := hDegreeBound20
    _ ≤ 4 * π ^ 2 * (fiberTranslationCentralizer ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max tailComplementSum 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (fiberTranslationCentralizer ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max tailComplementSum 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [hRpowNonneg3]

end ArithmeticResults

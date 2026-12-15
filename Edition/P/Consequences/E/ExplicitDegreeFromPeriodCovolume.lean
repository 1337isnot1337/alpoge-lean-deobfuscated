/- Reading edition
Combines explicit Petersson and period multiplier bounds with a covolume lower bound to
control degree in terms of level and invariant size.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds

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

private theorem log_sq_le_reciprocal_power (n M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
  have h2 : (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hSixteenLe : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := log_sq_le_delta_power _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [hSixteenLe]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem period_covolume_pos_and_inv_le2 (hA : PeriodCovolumeLowerBound) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : IsCompatiblePeriodPair W L) (hS : 0 < invariantSize W) :
    0 < periodCovolume L ∧ (periodCovolume L)⁻¹ ≤ 2 * invariantSize W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < invariantSize W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have hLow4 : 0 < (1 / 2) * (invariantSize W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have hCovolumePos2 : 0 < periodCovolume L := hLow4.trans_le h
  refine ⟨hCovolumePos2, ?_⟩
  rw [inv_le_comm₀ hCovolumePos2 (by positivity)]
  calc (2 * invariantSize W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (invariantSize W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ periodCovolume L := h

theorem degree_bound_of_periods_and_petersson : DegreeBoundOfPeriodsAndPetersson := by
  intro c P hIntegralScale hCoeff hPeriodMultiplier hScoreBound hCuspFormSize hCases4 n W L M f ⟨hΔ, hMin2, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hDeltaDef
  set a := (W.baseChange ℚ).LFunction
  have ha : satisfiesWeierstrassRecurrence W a := hIntegralScale W hΔ hMin2
  obtain ⟨c', hc1, hcle, hper⟩ := hPeriodMultiplier W L M f a hΔ hL hM ha hf
  have hA7 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, hDBound2⟩ := hScoreBound M f a c' L hM hc1 hA7 hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := invariantSize (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := invariant_size_pos_of_discr_ne_zero3 W hΔ
  obtain ⟨hCovolumePos2, hinv⟩ := period_covolume_pos_and_inv_le2 hCases4 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMPos : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have hcBound3 : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_sq_le_reciprocal_power n M hM) (sq_nonneg _)
  have hExp : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [hDeltaDef]
    push_cast
    field_simp
    ring
  have hP : peterssonNormSquared f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := hCuspFormSize (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [hExp] at h
  have hP0 : 0 ≤ peterssonNormSquared f := by
    unfold peterssonNormSquared
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have hRpowNonneg3 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add hMPos]; ring_nf
  have hDegreeBound20 : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * peterssonNormSquared f * (periodCovolume L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hCovolumePos2]
    exact hDBound2
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * peterssonNormSquared f * (periodCovolume L)⁻¹ := hDegreeBound20
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [hRpowNonneg3]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold degreeBoundConstant
      push_cast
      ring

end ArithmeticResults

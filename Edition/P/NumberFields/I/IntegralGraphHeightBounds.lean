/- Reading edition
Combines number field constant bounds and logarithmic norm properties to bound graph data,
controlling the accumulated error by 100(q + r)⁵(H + Λ).
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

private lemma quadratic_poly_le_pow_five {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hTwoLe7 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hrFourth : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma graph_error_le_scaled_fifth_power {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (quadratic_poly_le_pow_five (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem graph_bounds_of_integral_data (hC : NumberFieldConstantBounds) (hL : LogNormProperties) : GraphBoundsOfIntegralData := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hBlockH R
  obtain ⟨hD, hμ, hEllLe2, hΛ, hLamDeg⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logApproximationFactor F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLBound : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hPairNondeg : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogRankBound : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ fieldComplexity F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hLogNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLambdaEq4 : 1 + Real.log (finrank ℚ F) ≤ fieldComplexity F := by
      unfold fieldComplexity
      linarith
    exact (hLamDeg q).trans (mul_le_mul_of_nonneg_right hLambdaEq4 (by linarith))
  have hE := graph_error_le_scaled_fifth_power hr hH hΛ hEllLe2 hLogRankBound
  have ho : heightThreshold7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + fieldComplexity F) := rfl
  rw [← ho] at hE
  have hQMulNonneg : 0 ≤ (q : ℝ) * logApproximationFactor F := mul_nonneg hq hℓ
  have hRMulNonneg : 0 ≤ (r : ℝ) * logApproximationFactor F := mul_nonneg (by linarith) hℓ
  have hRPowMulNonneg : 0 ≤ (r : ℝ) ^ 4 * logApproximationFactor F := mul_nonneg (by positivity) hℓ
  have hqAux4 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hLBound
  have hONonneg : 0 ≤ heightThreshold7 q r F H := by linarith
  have hhNonneg2 : 0 ≤ h := hONonneg.trans hBlockH
  have hSumLeHalf : 0 ≤ (q : ℝ) * h := mul_nonneg hq hhNonneg2
  have hqSpec : 0 ≤ (q : ℝ) * heightThreshold7 q r F H := mul_nonneg hq hONonneg
  have hMulBound3 : 0 ≤ (K : ℝ) * h := mul_nonneg hK hhNonneg2
  have hKMulAux : 0 ≤ (K : ℝ) * heightThreshold7 q r F H := mul_nonneg hK hONonneg
  obtain ⟨hNonneg, hNondegPair, -⟩ := hL F (shearedFormValue j G z) (shearedFormValue j G z) R.value_ne_zero_iff_isUnitAt2 R.value_ne_zero_iff_isUnitAt2
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6, hAuxBound, hGrowth, hu⟩ := R.sizes
  have hφ := R.houseBound
  have hComparison35 : logHouse (z (.inl 2)) ≤ r * logHouse (z (.inl 2)) :=
    le_mul_of_one_le_left (logHouse_nonneg2 _) (by linarith)
  have hUpperBound10 : logHouse (z (.inl 0)) ≤ h + heightThreshold7 q r F H := by linarith
  have hKBound11 : (K : ℝ) * logHouse (z (.inl 0)) ≤ K * (h + heightThreshold7 q r F H) := mul_le_mul_of_nonneg_left hUpperBound10 hK
  have hScaleAux3 : h - heightThreshold7 q r F H ≤ logNorm2 (z (.inl 0)) := by linarith
  have hKReal : (K : ℝ) * (h - heightThreshold7 q r F H) ≤ K * logNorm2 (z (.inl 0)) := mul_le_mul_of_nonneg_left hScaleAux3 hK
  have hScaleComparison3 : (r : ℝ) * logHouse s₀ ≤ r * (2 * logApproximationFactor F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have prodB : logHouse (z (.inl 0)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have b1 : logHouse (z (.inl 1)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have b2 : logHouse (z (.inl 2)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have first_index_card_le_two_pow_T : logHouse (z (.inl 3)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hSecondBound : logHouse (z (.inl 7)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have first_construction_cost_le_size : logHouse (z (.inl 4)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have first_size_le_two_pow_T : logHouse (z (.inl 5)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hFirstBound : logHouse (z (.inl 6)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hBBound3 : logHouse (z (.inl 8)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hCw : logHouse (z (.inl 9)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨hNonneg, by linarith⟩, ⟨hUpperBound10, by linarith, hScaleAux3⟩, ⟨by linarith, by linarith⟩, by linarith [R.auxiliary_structure_of_components], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [prodB, b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3, hCw]
  · linarith [hu i]

end ArithmeticCore.NumberFields.CoordDual.Data2

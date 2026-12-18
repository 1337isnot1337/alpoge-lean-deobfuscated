/- Reading edition
Proves elementary real inequalities. Several error terms are absorbed into a bound
above a power of x, and combined errors into a power of x times a square root. A root
bound and a three-times-root bound are proved, and an approximation regime is derived
from large scale assumptions. The name `error_terms_le_power` bounds the terms by an
arbitrary quantity above a power of x, not by the power itself. The local names
`hwLeT` and `hwLeSqrtT` also state bounds with no w in their second uses.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.P.PathApproximationStability

@[expose] public section

noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.TaggedLevelReindexing

theorem error_terms_le_power {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (hOneLeT : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (hOneLeCPrime : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (hLNonneg : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have hXPowFactor : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hXPowFactor] at hR
  have hRhoSign : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases hRhoSign with hRhoSign | hRhoSign
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hRhoSign.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have hOneLeCPrimeXPowFour : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le hOneLeCPrime (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ hOneLeCPrimeXPowFour).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hSqrtTermBound : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL hLNonneg (by positivity)
  have hHundredAbsBMulLe : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have hOneDivTLeOne : 1 / T ≤ 1 := (div_le_one hTPos).mpr hOneLeT
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hXPowLeCube : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right hXPowLeCube (by positivity : (0 : ℝ) ≤ x ^ 7)
  have hBoundMulX := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have hThreeXAddPowSevenLe : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have hCubeMulBound := mul_le_mul_of_nonneg_left hThreeXAddPowSevenLe (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem combined_error_le_power_sqrt {x A ε o T Φ F c c' w auxScale : ℝ} (powerExponent a : ℕ) (hx : 10000 ≤ x) (hOneLeT : 1 ≤ T)
    (hw : x ^ (powerExponent + a + 6) ≤ w) (hwLeT : w ≤ T) (hwLeSqrtT : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (hEpsLeNegPow : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ powerExponent) (ho : o ≤ w⁻¹) (hInvScaleEq : auxScale = w⁻¹) (hOneLePhi : 1 ≤ Φ) (hPAux6 : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + auxScale + auxScale + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have hInvWNonneg : 0 ≤ w⁻¹ := by positivity
  have hSqrtTPos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTPos
  have hXNegAPos : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have hInvXPowLeXNegA : (x ^ powerExponent)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have hEpsLeXNegADivX : ε ≤ x ^ (-A) / x := by
    refine hEpsLeNegPow.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have hCDivCPrimeLeFour : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hCDivCPrimeLeFour
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + auxScale + auxScale ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul hEpsLeXNegADivX hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) hXNegAPos.le
      linarith
    rw [hInvScaleEq]
    linarith
  have hOneDivTLeInvW : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 hwLeT
  have hFDivSqrtTLePhiInvW : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 hwLeSqrtT) (by positivity) (by linarith)
  have hTwicePhiDivTLe : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hOneDivTLeInvW (by linarith)
  have hScaledPhiXPowLeW : 26 * Φ * x ^ powerExponent ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have hTwentySixXLeXPowSix : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left hTwentySixXLeXPowSix (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ powerExponent)
    linarith
  have hPhiInvLeHalf : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ powerExponent := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ powerExponent)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ powerExponent)⁻¹ / 2 * (26 * Φ * x ^ powerExponent) ≤ (x ^ powerExponent)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left hScaledPhiXPowLeW (by positivity)
      have h3 : (x ^ powerExponent)⁻¹ / 2 * (26 * Φ * x ^ powerExponent) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have hOneLeSqrtPhi : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hOneLePhi
  have hsum : ε * Real.sqrt (c / c') + auxScale + auxScale + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right hInvWNonneg hOneLeSqrtPhi
    linarith
  have hTwicePhiInvWLeMulSqrtPhi : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) hOneLeSqrtPhi
  have hErrorMulSqrtLe : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hScaledLeMulSqrt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOneLePhi hInvWNonneg) (Real.sqrt_nonneg Φ)
  linarith

theorem approxRegime_of_large_scales {H T : ℝ} {ω : ZeroEstimates.PrimeWeights2} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    ZetaTheory.TransferCertificate.ApproxRegime ((H * T) ^ 2) T (1 / T) := by
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeH : 1 ≤ H := le_trans (one_le_pow₀ hOneLeT) hH
  have hTLeHT : T ≤ H * T := le_mul_of_one_le_left hTPos.le hOneLeH
  have hOneLeHT : 1 ≤ H * T := hOneLeT.trans hTLeHT
  have hHTLeSq : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hOneLeHT (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (hTLeHT.trans hHTLeSq)), le_trans (by norm_num) hT, hTLeHT.trans hHTLeSq, ?_,
    le_rfl, (div_le_one hTPos).mpr hOneLeT, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem pow_le_rpow_inv_of_pow_mul_le {x T : ℝ} (hx1 : 1 ≤ x) (hTPos : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow hTPos.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem three_root_le_self {T : ℝ} (hTPos : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have hRootPowEqT : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [hRootPowEqT] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem combined_error_le_of_root_scale {x A ε o T Φ F c c' auxScale : ℝ} (powerExponent a : ℕ) (hx : 10000 ≤ x) (hOneLeT : 1 ≤ T)
    (hw : x ^ (powerExponent + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (hEpsLeNegPow : ε ≤ x ^ (-(A + 1))) (hA : A ≤ powerExponent)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (hInvScaleEq : auxScale = T ^ (-((1 / 3 : ℝ) ^ 5))) (hOneLePhi : 1 ≤ Φ) (hPAux6 : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + auxScale + auxScale + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hTPos : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have hwLeT : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = T := Real.rpow_one _
  have hwLeSqrtT : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hEqInvRootT : auxScale = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [hInvScaleEq, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg hTPos.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg hTPos.le]
    exact inv_anti₀ hw0 hwLeSqrtT
  refine combined_error_le_power_sqrt powerExponent a hx hOneLeT hw hwLeT ?_ hε0 hEpsLeNegPow hA ho' hEqInvRootT hOneLePhi hPAux6 hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact hwLeSqrtT

end ZetaTheory.ProfileFamilyConstruction.TaggedLevelReindexing

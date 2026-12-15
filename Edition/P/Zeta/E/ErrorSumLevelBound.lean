/- Reading edition
Bounds a sum of m doubled approximation errors, whose parameters depend on κ, m, B and N,
by the fifth digit-sum level when B·T⁴ ≤ N.
-/

module

public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallModulusShift.ErrorSum

open ZeroEstimates AuxiliaryTheory

theorem sum_approx_error_le_level_five {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {κ m : ℕ} {B N : ℝ} (hN : 0 < N) (hB₀ : 0 ≤ B)
    (hBN : B * sc.T ^ 4 ≤ N) (hκ : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∑ _i ∈ Finset.range m, 2 * hKBound6 (κ * (m + 1) * B / N) (κ * (m + 1) * Real.log 3) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hThirtySixLeT : (36 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (36 : ℝ) ≤ 10 ^ 2)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 5000)) hT.1)
  have hLowDigitSumFiveEq : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hLowDigitSumFiveEq]
  rcases Nat.eq_zero_or_pos κ with hKappa | hKappa
  · subst hKappa
    have hSqrtBound7 : hKBound6 0 0 = 0 := by
      unfold hKBound6
      rw [Real.zero_rpow (by norm_num)]
      simp
    simp only [Nat.cast_zero, zero_mul, zero_div, hSqrtBound7, mul_zero]
    exact (Real.rpow_pos_of_pos hTPos _).le
  have hu1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hOneLeKappa : (1 : ℝ) ≤ κ := by exact_mod_cast hKappa
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hOneLeKappa) (by linarith : (0 : ℝ) ≤ m + 1)]
  have hS : (κ : ℝ) * (m + 1) ≤ sc.T := hκ.trans hu1
  have hS0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
  have hRatioLeInvT4 : B / N ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hN]
    have hT4Pos : 0 < sc.T ^ 4 := by positivity
    calc B = B * sc.T ^ 4 * (sc.T ^ 4)⁻¹ := by field_simp
      _ ≤ N * (sc.T ^ 4)⁻¹ := by gcongr
      _ = (sc.T ^ 4)⁻¹ * N := mul_comm _ _
  have hScaledRatioNonneg : 0 ≤ (κ : ℝ) * (m + 1) * B / N := by positivity
  have hτ : (κ : ℝ) * (m + 1) * B / N ≤ sc.T ^ (-3 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N = ((κ : ℝ) * (m + 1)) * (B / N) := by ring
      _ ≤ sc.T * (sc.T ^ 4)⁻¹ := mul_le_mul hS hRatioLeInvT4 (div_nonneg hB₀ hN.le) hTPos.le
      _ = sc.T ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
        field_simp
  have hRatioRpowBound : ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-2 : ℝ) := by
    calc ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hScaledRatioNonneg hτ (by norm_num)
      _ = sc.T ^ ((-3 : ℝ) * (3 / 4)) := (Real.rpow_mul hTPos.le _ _).symm
      _ ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hh : (κ : ℝ) * (m + 1) * Real.log 3 ≤ 2 * sc.T := by
    calc (κ : ℝ) * (m + 1) * Real.log 3 ≤ sc.T * 2 := mul_le_mul hS hLogThreeLeTwo hLogThreeNonneg hTPos.le
      _ = 2 * sc.T := mul_comm _ _
  have hScaledLogThreeNonneg : 0 ≤ (κ : ℝ) * (m + 1) * Real.log 3 := mul_nonneg hS0 hLogThreeNonneg
  have hRatioLogProductBound : (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 2 * sc.T ^ (-2 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ sc.T ^ (-3 : ℝ) * (2 * sc.T) :=
          mul_le_mul hτ hh hScaledLogThreeNonneg (Real.rpow_nonneg hTPos.le _)
      _ = 2 * (sc.T ^ (-3 : ℝ) * sc.T) := by ring
      _ = 2 * sc.T ^ (-2 : ℝ) := by
        rw [← Real.rpow_add_one hTPos.ne']
        norm_num
  have hk : hKBound6 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 3 * sc.T ^ (-1 : ℝ) := by
    unfold hKBound6
    have hsq : (3 * sc.T ^ (-1 : ℝ)) ^ 2 = 9 * sc.T ^ (-2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-1 : ℝ)) 2, ← Real.rpow_mul hTPos.le]
      norm_num
    have h2 := Real.rpow_nonneg hTPos.le (-2 : ℝ)
    calc Real.sqrt (3 * ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) +
          (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3))
        ≤ Real.sqrt ((3 * sc.T ^ (-1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 3 * sc.T ^ (-1 : ℝ) := Real.sqrt_sq (by positivity)
  have hSqrtBound7 : 0 ≤ hKBound6 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) := Real.sqrt_nonneg _
  have hSixLeSqrtT : (6 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have hSixEqSqrtThirtySix : (6 : ℝ) = (36 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hSixEqSqrtThirtySix]
    exact Real.rpow_le_rpow (by norm_num) hThirtySixLeT (by norm_num)
  calc (m : ℝ) * (2 * hKBound6 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3))
      ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (3 * sc.T ^ (-1 : ℝ))) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
    _ = 6 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by ring
    _ ≤ sc.T ^ ((1 : ℝ) / 2) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hSixLeSqrtT (by positivity)
    _ = sc.T ^ ((1 : ℝ) / 2 + 1 / 1000 + (-1)) := by rw [Real.rpow_add hTPos, Real.rpow_add hTPos]; ring
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)

end ZetaTheory.Filter.SmallModulusShift.ErrorSum

end

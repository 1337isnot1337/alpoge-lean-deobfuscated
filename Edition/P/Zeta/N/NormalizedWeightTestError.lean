/- Reading edition
Proves `neg_rpow_le_div_of_exponent_gap` and `weight_test_cost_bound`. The first
lemma bounds a negative power of `T` under an exponent gap. The theorem assumes
`PrimePowerApproximation.isAdmissible2 sc`, `1 ≤ M`, `2 * P ≤ M`, `M` at most
`sc.T ^ (1 / 1000 : ℝ)`, `sc.T ^ 10` at most `t`, and nonnegativity of `o'` and `x`,
with no sign assumption on `δ`. It bounds the displayed expression, divided in part
by `Real.sqrt M`, by `δ + 100 * o' + 2 * o₁ sc + 100 / t + x`. Note the
`PrimePowerApproximation.lowDigitSum` terms unfold to negative powers of `sc.T`. No
digit sum is computed here. The names `hTPos4` and `hOneLeT5` each bind facts about
both `T` and `sc.T` in different places.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.WeightTestEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

private lemma neg_rpow_le_div_of_exponent_gap {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have hTenFifthLeTPowDiff : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg hTPos4.le, ← Real.rpow_add hTPos4]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem weight_test_cost_bound {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (hMLeTPowOneOverThousand : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (PrimePowerApproximation.lowDigitSum sc 1 + 30 / t)) +
        PrimePowerApproximation.lowDigitSum sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * PrimePowerApproximation.lowDigitSum sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨hTLower, -, he⟩ := hT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTLower
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  set o := o₁ sc with hoEq
  set s := Real.sqrt (M : ℝ) with hSEqSqrtM
  set p := Real.sqrt (P : ℝ) with hpDef
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [hSEqSqrtM]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have hTwicePLeM : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have hSLeM : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have hOPos : 0 < o := by rw [hoEq, o₁, PrimePowerApproximation.lowDigitSum]; exact Real.rpow_pos_of_pos hTPos4 _
  have hTTenthPos : (0 : ℝ) < sc.T ^ 10 := by positivity
  have htPos : (0 : ℝ) < t := lt_of_lt_of_le hTTenthPos ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [hoEq, o₁, PrimePowerApproximation.lowDigitSum]; norm_num
  have hLowDigitSumOneEq : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
  have hLowDigitSumTwoEq : PrimePowerApproximation.lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
  have hLowDigitSumThreeEq : PrimePowerApproximation.lowDigitSum sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [PrimePowerApproximation.lowDigitSum]; norm_num
  have hLowDigitSumOneLe : PrimePowerApproximation.lowDigitSum sc 1 ≤ o / 10 ^ 5 := by rw [hLowDigitSumOneEq, ho]; exact neg_rpow_le_div_of_exponent_gap hTLower (by norm_num)
  have hLowDigitSumTwoLe : PrimePowerApproximation.lowDigitSum sc 2 ≤ o / 10 ^ 5 := by rw [hLowDigitSumTwoEq, ho]; exact neg_rpow_le_div_of_exponent_gap hTLower (by norm_num)
  have hLowDigitSumThreeLe : PrimePowerApproximation.lowDigitSum sc 3 ≤ o / 10 ^ 5 := by rw [hLowDigitSumThreeEq, ho]; exact neg_rpow_le_div_of_exponent_gap hTLower (by norm_num)
  have hDigitBound : M * PrimePowerApproximation.lowDigitSum sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [hLowDigitSumOneEq]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add hTPos4]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact neg_rpow_le_div_of_exponent_gap hTLower (by norm_num)
  have hEBound7 : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right hMLeTPowOneOverThousand (Real.rpow_nonneg hTPos4.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add hTPos4]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact neg_rpow_le_div_of_exponent_gap hTLower (by norm_num)
  have hDivBound3 : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have hTRpowTenEqPow : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg hTPos4.le, hTRpowTenEqPow, one_div]
      exact inv_anti₀ hTTenthPos ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add hTPos4]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact neg_rpow_le_div_of_exponent_gap hTLower (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr htPos.le
  have hMulInvBound : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact hDivBound3
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans hSLeM) hu
  have hInvTLeSMulInvT : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have hPXLeSX : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have hTwicePOLeScaledSO : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 hOPos.le
  have hOLeSO : o ≤ s * o := le_mul_of_one_le_left hOPos.le hs1
  have hOPrimeLeSOPrime : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have hSOPrimeNonneg : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : PrimePowerApproximation.lowDigitSum sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right hLowDigitSumOneLe hs0.le
  have g2 : PrimePowerApproximation.lowDigitSum sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right hLowDigitSumTwoLe hs0.le
  have hLowDigitSumThreeMulSLe : PrimePowerApproximation.lowDigitSum sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right hLowDigitSumThreeLe hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [hOPos]) (by linarith [hEBound7])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hDigitBound g1 g2 hLowDigitSumThreeMulSLe hmax
  linarith [hDigitBound, g1, g2, hLowDigitSumThreeMulSLe, hmax, f1, f2, hInvTLeSMulInvT, hPXLeSX, hTwicePOLeScaledSO, hOLeSO, hOPrimeLeSOPrime, hSOPrimeNonneg, hMulInvBound]

end ZetaTheory.WeightedStepFiberCompatibility.WeightTestEstimates

/- Reading edition
Shows that a sum of logarithmic and square root error terms is eventually bounded by x⁵
uniformly over parameters satisfying the given growth constraints.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.WeightedNormEstimates2

theorem eventually_error_le_pow_five (d alpha5 beta5 gamma12 : ℝ) (hd : 1 ≤ d) (hOneLeAlpha : 1 ≤ alpha5) (hOneLeBeta4 : 1 ≤ beta5) (hGammaNonneg13 : 0 ≤ gamma12) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq interpVal m errorTerm19 : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + alpha5 * Real.log x →
      0 ≤ interpVal → interpVal ≤ beta5 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ errorTerm19 → errorTerm19 ≤ gamma12 →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * interpVal + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          errorTerm19 * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have hDNonneg : 0 ≤ d := by linarith
  have hFactorNonneg : 0 ≤ alpha5 := by linarith
  have hFactorNonneg3 : 0 ≤ beta5 := by linarith
  set C : ℝ := 210 * alpha5 ^ 2 * (11 * d * beta5 + 22 * d * alpha5) + 44 * d * alpha5 * gamma12 with hCEq
  have hCNonneg : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq interpVal m errorTerm19 hLogQNonneg hlq hLogZNonneg hLogAux hm0 hm hLogQNatNonneg hLogQ
  have hSixteenLeX : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have hFourLeY : 4 ≤ y := by nlinarith
  have hCLeY : C ≤ y := by nlinarith
  have hLogYSqLeTwoY : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have hLogYSqNonneg : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hOneLeMulY : 1 ≤ alpha5 * y := by nlinarith
  have hq : lq ≤ 3 * alpha5 * y := by nlinarith
  have hScaledLeTwoFactorY : interpVal ≤ 2 * beta5 * y := by nlinarith
  have hMLeFiveYFourth : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * interpVal + 1) ≤ 11 * d * beta5 * y ^ 3 := by
    have hA : d * m * interpVal ≤ d * (5 * y ^ 4) * (2 * beta5 * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMLeFiveYFourth hDNonneg) hScaledLeTwoFactorY hLogZNonneg (by positivity)
    have hOneLeDMul : 1 ≤ d * beta5 := one_le_mul_of_one_le_of_one_le hd hOneLeBeta4
    have hOneLeYFifth : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * beta5 * y ^ 5 := one_le_mul_of_one_le_of_one_le hOneLeDMul hOneLeYFifth
    have hQ : 1 ≤ 11 * d * beta5 * y := by
      have := one_le_mul_of_one_le_of_one_le hOneLeDMul (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * beta5 * y ^ 5) ≤ 11 * (d * beta5 * y ^ 5) * (11 * d * beta5 * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * interpVal + 1 ≤ (11 * d * beta5 * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * interpVal + 1) ≤ Real.sqrt ((11 * d * beta5 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * beta5 * y ^ 3 := Real.sqrt_sq (by positivity)
  have hYSqMulSqrtBound : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * alpha5 * y ^ 3 := by
    have hOneLeYSq : 1 ≤ y ^ 2 := by linarith
    have hYMulOneLeYMulY : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ alpha5 * y ^ 2 := mul_le_mul_of_nonneg_right hOneLeAlpha (by positivity)
    have e2 : alpha5 * y ≤ alpha5 * (y * y) := mul_le_mul_of_nonneg_left (by linarith) hFactorNonneg
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * alpha5 * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * alpha5 * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have hOneLeScaledD : 1 ≤ 22 * d * alpha5 := by
      have := one_le_mul_of_one_le_of_one_le hd hOneLeAlpha
      linarith
    have h3 : 22 * d * alpha5 * y ^ 2 ≤ 22 * d * alpha5 * y ^ 2 * (22 * d * alpha5) :=
      le_mul_of_one_le_right (by positivity) hOneLeScaledD
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * alpha5 * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * alpha5 * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * alpha5 * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * alpha5 * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * alpha5 * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * alpha5 * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * interpVal + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * alpha5 * y) * (1 + 2 * (3 * alpha5 * y)) := by
    have h := mul_le_mul hq hq hLogQNonneg (by positivity)
    linarith
  have hT := add_le_add hs1 hYSqMulSqrtBound
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * alpha5 * y) * (1 + 2 * (3 * alpha5 * y))) :=
    mul_le_mul hMLeFiveYFourth hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : errorTerm19 * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      gamma12 * (2 * (y ^ 2) ^ 2) * (22 * d * alpha5 * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hLogQ (by positivity)) hYSqMulSqrtBound (by positivity) (by positivity)
  have hK : 0 ≤ 30 * alpha5 * y ^ 8 * (11 * d * beta5 + 22 * d * alpha5) := by positivity
  have h7 : 1 + 6 * alpha5 * y ≤ 7 * alpha5 * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * alpha5 * y) * (1 + 2 * (3 * alpha5 * y))) *
      (11 * d * beta5 * y ^ 3 + 22 * d * alpha5 * y ^ 3) ≤
      210 * alpha5 ^ 2 * (11 * d * beta5 + 22 * d * alpha5) * y ^ 9 :=
    calc _ = 30 * alpha5 * y ^ 8 * (11 * d * beta5 + 22 * d * alpha5) * (1 + 6 * alpha5 * y) := by ring
      _ ≤ 30 * alpha5 * y ^ 8 * (11 * d * beta5 + 22 * d * alpha5) * (7 * alpha5 * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : gamma12 * (2 * (y ^ 2) ^ 2) * (22 * d * alpha5 * y ^ 3) ≤ 44 * d * alpha5 * gamma12 * y ^ 9 :=
    calc _ = 44 * d * alpha5 * gamma12 * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * alpha5 * gamma12 * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have hCMulYNinthLe : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right hCLeY (by positivity)
  have hYSqFifthEqYMulYNinth : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have hSumEqCMulYNinth : 210 * alpha5 ^ 2 * (11 * d * beta5 + 22 * d * alpha5) * y ^ 9 + 44 * d * alpha5 * gamma12 * y ^ 9 = C * y ^ 9 := by
    rw [hCEq]; ring
  linarith

end ZetaTheory.WeightedNormEstimates2

end

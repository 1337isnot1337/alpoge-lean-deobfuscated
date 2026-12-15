/- Reading edition
Checks explicit numeric inequalities for the radius 1/(6(A+1)(n+1)) and the resulting
exponents, then specializes the general near-one estimate to prove the stated bound with
an explicit natural-number constant.
-/

module

public import P.Consequences.E.ExplicitAnalyticConstantsAndStatements
import P.Consequences.N.NonvanishingGrowthBoundNearOne

@[expose] public section

namespace ArithmeticResults

private lemma exp_le_three_pow (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma nearOneRadius_pos_le_half_mul (A n : ℕ) : 0 < nearOneRadius A n ∧
    nearOneRadius A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * nearOneRadius A n = 1 := by
  have hANonneg27 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hnPos18 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [nearOneRadius]; positivity, ?_, by rw [nearOneRadius]; field_simp⟩
  rw [nearOneRadius, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg hANonneg27 hnPos18]

private lemma exponent_ratio_le_linear (A n : ℕ) :
    (1 - nearOneRadius A n / (4 - nearOneRadius A n)) /
      (1 - (1 - nearOneRadius A n / (4 - nearOneRadius A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, hEtaLe, hEtaBound22⟩ := nearOneRadius_pos_le_half_mul A n
  generalize nearOneRadius A n = η at hη hEtaLe hEtaBound22 ⊢
  have hDenomNe : 4 - η ≠ 0 := by linarith
  have hEtaIdentity : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at hEtaIdentity ⊢
  nlinarith

private lemma inv_scale_le_poly (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * nearOneRadius A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have hANonneg27 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hnPos18 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpLePow : Real.exp 25 ≤ 3 ^ 25 := by
    have := exp_le_three_pow 25
    rwa [Nat.cast_ofNat] at this
  have hExpBound : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul hExpLePow hExpLePow (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * nearOneRadius A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [nearOneRadius]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExpBound (by norm_num)) (by positivity)) (by positivity)

private lemma exp_bound_le_nearOneConst (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ nearOneConst A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, nearOneConst, Nat.cast_pow, Nat.cast_ofNat]
  convert exp_le_three_pow (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem near_one_bound_explicit : NearOneBoundStatement := by
  intro A n G m hm hG hz h4 hA s hs
  have hANonneg27 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, hEtaLe, hEtaBound22⟩ := nearOneRadius_pos_le_half_mul A n
  have hSmallBound : 6 * ((A : ℝ) + 1) * nearOneRadius A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hOneLe : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := norm_le_exp_near_one_of_growth (by linarith) hm hη hEtaLe (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) hSmallBound hOneLe (inv_scale_le_poly A n)
    (exponent_ratio_le_linear A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (exp_bound_le_nearOneConst A n) (Real.exp_pos _).le)

end ArithmeticResults

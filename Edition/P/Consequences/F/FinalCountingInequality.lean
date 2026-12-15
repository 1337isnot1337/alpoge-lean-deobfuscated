/- Reading edition
Proves an exponential counting inequality comparing a scaled weight raised to a large
power with (2ᵀ + 1)ᴺ, by bounding the weight exponentially under explicit parameter
constraints.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open Real

private lemma weight_le_exp_bound {p N T : ℕ} {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (hPLeExp : (p : ℝ) ≤ exp (l / 100)) (hNLe33 : N ≤ p ^ 4) :
    stripSupBound p N T l w ≤ 2 * exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
  have hPFourthLeExp : (p : ℝ) ^ 4 ≤ exp (4 * (l / 100)) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_nat_mul]; norm_num
  have hN : (N : ℝ) ≤ exp (4 * (l / 100)) :=
    le_trans (by exact_mod_cast hNLe33) hPFourthLeExp
  have h2 : (2 : ℝ) ^ T ≤ exp T := by
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp T := by rw [← Real.exp_nat_mul, mul_one]
  have hDivWSqLeExp : ((p : ℝ) / w) ^ 2 ≤ exp (4 * (l / 100)) := by
    calc ((p : ℝ) / w) ^ 2 = ((p : ℝ) * w⁻¹) ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ (exp (l / 100) * exp (l / 100)) ^ 2 := by
          gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have hX : (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) *
      (((p : ℝ) / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 ≤
      exp (4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
    calc _ ≤ exp (4 * (l / 100)) * (exp (4 * (l / 100)) * exp T * exp l) *
          (exp (4 * (l / 100)) * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [sq]; simp only [← Real.exp_add]; ring_nf
  have h1 : 1 ≤ exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := Real.one_le_exp (by positivity)
  unfold stripSupBound
  linarith

private lemma scaled_weight_le_exp {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (hPLeExp : (p : ℝ) ≤ exp (l / 100)) (hNLe33 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) :
    5 * stripSupBound p N T l w / exp (-(3 * l ^ 2 * T)) ≤ exp (4 * l ^ 2 * T) := by
  have hM := weight_le_exp_bound (T := T) (by linarith) hw hwl hPLeExp hNLe33
  set Q := 4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)
    with hQDef
  have hOneLeL13 : 1 ≤ l := by linarith
  have hll : l ≤ l ^ 15 := le_self_pow₀ hOneLeL13 (by norm_num)
  have hOneLeT26 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ hOneLeL13) hT
  have hTenPowLeLSq : (10 : ℝ) ^ 16 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
      _ ≤ l ^ 2 := by gcongr
  have hQ : 9 + Q + 3 * l ^ 2 * T ≤ 4 * l ^ 2 * T := by
    have hPowerProductEq : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
    have hTenPowMulTLe : (10 : ℝ) ^ 16 * T ≤ l ^ 2 * T := by gcongr
    rw [hQDef, hPowerProductEq]
    linarith
  have h5 : 5 * stripSupBound p N T l w ≤ exp 9 * exp Q := by
    have hTenLeExpNine : (10 : ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right hTenLeExpNine (exp_pos Q).le]
  rw [Real.exp_neg, div_inv_eq_mul]
  calc 5 * stripSupBound p N T l w * exp (3 * l ^ 2 * T) ≤ exp 9 * exp Q * exp (3 * l ^ 2 * T) :=
        mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = exp (9 + Q + 3 * l ^ 2 * T) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp (4 * l ^ 2 * T) := Real.exp_le_exp.mpr hQ

private lemma cast_double_product_le {T : ℕ} {l : ℝ} (hl : 0 < l) :
    ((2 * (gridSize l T * (2 * T)) : ℕ) : ℝ) ≤ 4 * T * (2 * (T / l ^ 5) + 3) := by
  have hc : (⌈l ^ 2 * T / l ^ 7⌉₊ : ℝ) < T / l ^ 5 + 1 := by
    have h : l ^ 2 * T / l ^ 7 = T / l ^ 5 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [← h]
    exact Nat.ceil_lt_add_one (by positivity)
  have hTNonneg22 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  unfold gridSize
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc.le hTNonneg22]

theorem counting_inequality_holds : PigeonholeParameterInequality := by
  intro p N T l w _ hl hw hwl hPLeExp hT _ hNLe33 hFinalBound
  have hLPos : 0 < l := by linarith
  have hOneLeL13 : 1 ≤ l := by linarith
  have hOneLeT26 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ hOneLeL13) hT
  have hTNonneg22 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hNNeZero : N ≠ 0 := by
    rintro rfl
    have h0 : (T : ℝ) ^ 2 ≤ 0 := by exact_mod_cast (show T ^ 2 ≤ 0 by simpa using hFinalBound)
    nlinarith
  have hStripRatioNonneg : 0 ≤ 5 * stripSupBound p N T l w / exp (-(3 * l ^ 2 * T)) := by
    unfold stripSupBound; positivity
  have hA := scaled_weight_le_exp hl hw hwl hPLeExp hNLe33 hT
  have hE := cast_double_product_le (T := T) hLPos
  have hu : l ^ 2 * (T / l ^ 5) * 10 ^ 24 ≤ T := by
    have h3 : (10 : ℝ) ^ 24 ≤ l ^ 3 := by
      calc (10 : ℝ) ^ 24 = (10 ^ 8) ^ 3 := by norm_num
        _ ≤ l ^ 3 := by gcongr
    have h : l ^ 2 * (T / l ^ 5) = T / l ^ 3 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 hTNonneg22
  have hScaledLSqLeT : (10 : ℝ) ^ 104 * l ^ 2 ≤ T := by
    have h13 : (10 : ℝ) ^ 104 ≤ l ^ 13 := by
      calc (10 : ℝ) ^ 104 = (10 ^ 8) ^ 13 := by norm_num
        _ ≤ l ^ 13 := by gcongr
    calc (10 : ℝ) ^ 104 * l ^ 2 ≤ l ^ 13 * l ^ 2 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  have hTSqLeScaledN : (T : ℝ) ^ 2 ≤ 10 ^ 13 * N := by exact_mod_cast hFinalBound
  have hGridProductLe : ((2 * (gridSize l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T) ≤ N * (T * log 2) := by
    have s1 := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℝ) ≤ 4 * l ^ 2 * T)
    have s2 : 4 * T * (2 * (T / l ^ 5) + 3) * (4 * l ^ 2 * T) =
        32 * T ^ 2 * (l ^ 2 * (T / l ^ 5)) + 48 * (l ^ 2 * T ^ 2) := by ring
    have hTSqMulU := mul_le_mul_of_nonneg_left hu (sq_nonneg (T : ℝ))
    have hMulTSqLe := mul_le_mul_of_nonneg_right hScaledLSqLeT (sq_nonneg (T : ℝ))
    have hMulTLe := mul_le_mul_of_nonneg_right hTSqLeScaledN hTNonneg22
    have hMulLogTwoLe := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (mul_nonneg (Nat.cast_nonneg N) hTNonneg22 : (0 : ℝ) ≤ N * T)
    have hNTNonneg : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg N) hTNonneg22
    have hTCubeNonneg : (0 : ℝ) ≤ T ^ 3 := pow_nonneg hTNonneg22 3
    nlinarith
  calc (5 * stripSupBound p N T l w / exp (-(3 * l ^ 2 * T))) ^ (2 * (gridSize l T * (2 * T)))
      ≤ exp (4 * l ^ 2 * T) ^ (2 * (gridSize l T * (2 * T))) := by gcongr
    _ = exp (((2 * (gridSize l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ exp (N * (T * log 2)) := Real.exp_le_exp.mpr hGridProductLe
    _ = (exp (log 2) ^ T) ^ N := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = ((2 : ℝ) ^ T) ^ N := by rw [Real.exp_log two_pos]
    _ < (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
        push_cast
        exact pow_lt_pow_left₀ (by linarith) (by positivity) hNNeZero

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

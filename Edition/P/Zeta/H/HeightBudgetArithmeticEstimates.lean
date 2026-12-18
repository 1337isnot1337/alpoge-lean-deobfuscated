/- Reading edition
Collects real-power and logarithmic inequalities, bounds on the width denominator and
stage count, and combines them to show the total height budget plus depth term is at most
h·S⁴⁸. Warnings: `hFrickeTransform` is only the bound β₀ ≤ 1/100, and
`first_index_card_le_two_pow_T` names plain power comparisons, not a cardinality bound.
`hOneLePairDegree`, `hSquareLower`, `hPowBound30`, `hSqBound10`, `hScaledLe10`,
`hLogRatioLe6` and `hLogbBound` each carry more than one meaning in this file.
-/

module

public import P.Zeta.D.DyadicDepthPowerBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation

theorem rpow_mul_pow_seven_le {x a c : ℝ} (hx : 1 ≤ x) (h : a + 7 ≤ c) : x ^ a * x ^ 7 ≤ x ^ c := by
  have hx0 : 0 < x := by linarith
  have e : x ^ a * x ^ 7 = x ^ (a + 7) := by
    rw [Real.rpow_add hx0]
    congr 1
    exact_mod_cast (Real.rpow_natCast x 7).symm
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx h

theorem rpow_hundred_mul_eq_pow {x c : ℝ} (hx : 0 ≤ x) : x ^ (100 * c) = (x ^ c) ^ 100 := by
  rw [mul_comm, Real.rpow_mul hx]
  exact_mod_cast Real.rpow_natCast (x ^ c) 100

theorem mul_sq_le_sq_of_small {x B n : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) (hnNonneg : 0 ≤ n) (hn : n ≤ x ^ (9 / 10 : ℝ))
    (hxB : (B + 1) ^ 5 ≤ x) : B * n ^ 2 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : n ^ 2 ≤ x ^ (9 / 5 : ℝ) := by
    have h := pow_le_pow_left₀ hnNonneg hn 2
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num at h
    exact h
  have h2 : B + 1 ≤ x ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hxB (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have h3 : x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h4 : 0 ≤ x ^ (9 / 5 : ℝ) := by positivity
  rw [← h3]
  calc B * n ^ 2 ≤ B * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) h4

theorem weighted_energy_nonneg {K h W lq x n c₁ β₀ C δ' : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hβ₀ : 0 < β₀) (hFrickeTransform : β₀ ≤ 1 / 100) (hW : K * (c₁ ^ 2 * n / (4 * β₀)) ≤ W)
    (hlq : x ^ 2 ≤ lq) (hOneLePairDegree : 0 ≤ δ') (key : |C| * n ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2) :
    0 ≤ h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) := by
  have hLogXNonneg3 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogN4 : 0 ≤ Real.log n := Real.log_nonneg hn
  have hLogLe34 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have hScaledLe : 25 * (c₁ ^ 2 * n) ≤ c₁ ^ 2 * n / (4 * β₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ c₁ ^ 2 * n := by positivity
    nlinarith
  have a1 : K * (25 * (c₁ ^ 2 * n)) ≤ W := le_trans (mul_le_mul_of_nonneg_left hScaledLe hK) hW
  have a2 : 0 ≤ K * (25 * (c₁ ^ 2 * n)) := by positivity
  have t1 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * lq := by
    have hWNonneg8 : 0 ≤ W := le_trans a2 a1
    calc h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * x ^ 2 := by gcongr
      _ ≤ h * W * lq := by gcongr
  have hb : -(|C| * Real.log n) ≤ C * Real.log n + δ' * Real.log x := by
    have e1 := neg_abs_le C
    have e2 : -|C| * Real.log n ≤ C * Real.log n := mul_le_mul_of_nonneg_right e1 hLogN4
    have hProdNonneg := mul_nonneg hOneLePairDegree hLogXNonneg3
    linarith
  have hc : |C| * n * Real.log n ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have : |C| * n * Real.log n ≤ |C| * n * n := by
      apply mul_le_mul_of_nonneg_left hLogLe34
      have := abs_nonneg C
      positivity
    have e : |C| * n * n = |C| * n ^ 2 := by ring
    linarith
  have hNegLogLe : K * h * n ^ 2 * (-(|C| * Real.log n)) ≤ K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hMainTermLe : K * h * n * (|C| * n * Real.log n) ≤ K * h * n * (25 * c₁ ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have e1 : K * h * n ^ 2 * (-(|C| * Real.log n)) = -(K * h * n * (|C| * n * Real.log n)) := by ring
  have e2 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 = K * h * n * (25 * c₁ ^ 2 * x ^ 2) := by ring
  linarith

theorem weighted_energy_le_quartic {K P h W lq x n logConst C δ δ' : ℝ} (hK : 0 ≤ K) (hKP : K ≤ P) (hh : 0 ≤ h)
    (hn : 1 ≤ n) (hnx : n ≤ x) (hWNonneg8 : 0 ≤ W) (hW : W ≤ K * n) (hLqNonneg : 0 ≤ lq)
    (hlq : lq ≤ 2 * x ^ 2 + logConst * n + Real.log x ^ 3) (hLogConstNonneg : 0 ≤ logConst) (hDeltaPrimeNonneg : 0 ≤ δ') (hOneLePairDegree : δ' ≤ δ) :
    h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤
      h * (P * x ^ 4) * (3 + logConst + |C| + δ) := by
  have hx1 : 1 ≤ x := le_trans hn hnx
  have hx0 : 0 < x := by linarith
  have hLogXNonneg3 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogXLeX : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hLogN4 : 0 ≤ Real.log n := Real.log_nonneg hn
  have hLogLe34 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have hLqLe : lq ≤ (3 + logConst) * x ^ 3 := by
    have a1 : Real.log x ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hLogXNonneg3 hLogXLeX 3
    have a2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    have a3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
    have hSquareLower : logConst * n ≤ logConst * x ^ 3 := mul_le_mul_of_nonneg_left (le_trans hnx a3) hLogConstNonneg
    have e : (3 + logConst) * x ^ 3 = 3 * x ^ 3 + logConst * x ^ 3 := by ring
    linarith
  have hWLe : W ≤ P * x := le_trans hW (mul_le_mul hKP hnx (by linarith) (by linarith))
  have t1 : h * W * lq ≤ h * (P * x) * ((3 + logConst) * x ^ 3) := by
    have : W * lq ≤ (P * x) * ((3 + logConst) * x ^ 3) := mul_le_mul hWLe hLqLe hLqNonneg (by nlinarith)
    have e1 : h * W * lq = h * (W * lq) := by ring
    have e2 : h * (P * x) * ((3 + logConst) * x ^ 3) = h * ((P * x) * ((3 + logConst) * x ^ 3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hh
  have hb : C * Real.log n + δ' * Real.log x ≤ (|C| + δ) * x := by
    have a1 : C * Real.log n ≤ |C| * x := by
      have b1 : C * Real.log n ≤ |C| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self C) hLogN4
      have b2 : |C| * Real.log n ≤ |C| * x :=
        mul_le_mul_of_nonneg_left (le_trans hLogLe34 hnx) (abs_nonneg C)
      linarith
    have a2 : δ' * Real.log x ≤ δ * x := mul_le_mul hOneLePairDegree hLogXLeX hLogXNonneg3 (le_trans hDeltaPrimeNonneg hOneLePairDegree)
    have e : (|C| + δ) * x = |C| * x + δ * x := by ring
    linarith
  have hKnSqLe : K * n ^ 2 ≤ P * x ^ 2 :=
    mul_le_mul hKP (pow_le_pow_left₀ (by linarith) hnx 2) (by positivity) (by linarith)
  have hCdXNonneg : 0 ≤ (|C| + δ) * x := by
    have := abs_nonneg C
    have := le_trans hDeltaPrimeNonneg hOneLePairDegree
    positivity
  have t2 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ P * h * x ^ 2 * ((|C| + δ) * x) := by
    have a1 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ K * h * n ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have a2 : K * n ^ 2 * ((|C| + δ) * x) ≤ P * x ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_right hKnSqLe hCdXNonneg
    have a3 : h * (K * n ^ 2 * ((|C| + δ) * x)) ≤ h * (P * x ^ 2 * ((|C| + δ) * x)) :=
      mul_le_mul_of_nonneg_left a2 hh
    have e1 : K * h * n ^ 2 * ((|C| + δ) * x) = h * (K * n ^ 2 * ((|C| + δ) * x)) := by ring
    have e2 : P * h * x ^ 2 * ((|C| + δ) * x) = h * (P * x ^ 2 * ((|C| + δ) * x)) := by ring
    linarith
  have hTermLe : P * h * x ^ 2 * ((|C| + δ) * x) ≤ P * h * x ^ 4 * (|C| + δ) := by
    have hXCubeLe : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hP0 : 0 ≤ P := le_trans hK hKP
    have hCdNonneg : 0 ≤ |C| + δ := by
      have := abs_nonneg C
      have := le_trans hDeltaPrimeNonneg hOneLePairDegree
      positivity
    have e1 : P * h * x ^ 2 * ((|C| + δ) * x) = (P * h * (|C| + δ)) * x ^ 3 := by ring
    have e2 : P * h * x ^ 4 * (|C| + δ) = (P * h * (|C| + δ)) * x ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hXCubeLe (by positivity)
  have e : h * (P * x ^ 4) * (3 + logConst + |C| + δ) =
      h * (P * x) * ((3 + logConst) * x ^ 3) + P * h * x ^ 4 * (|C| + δ) := by ring
  linarith

theorem widthDenominator_bounds {N n M : ℕ} (hK : 1 ≤ ((N * n * M : ℕ) : ℝ)) :
    0 < (invSqrtGridCard N n M : ℝ) ∧ (invSqrtGridCard N n M : ℝ) ≤ 1 ∧ 1 / (invSqrtGridCard N n M : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
  have ha : (invSqrtGridCard N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold invSqrtGridCard
    exact Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [ha]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num), ?_⟩
  rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h := Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem stageCount_le (d n : ℕ) : (stageCount2 d n : ℝ) ≤ 3000 * d * n ^ 2 := by
  have h1 : fiftyTimes n * (fiftyTimes n + 1) / 2 + (fiftyTimes n + 1) * n ≤ 3000 * n ^ 2 := by
    unfold fiftyTimes
    have := Nat.div_le_self (50 * n * (50 * n + 1)) 2
    have := Nat.le_self_pow (two_ne_zero) n
    nlinarith
  have h2 : stageCount2 d n ≤ d * (3000 * n ^ 2) := Nat.mul_le_mul_left d h1
  have h3 : (stageCount2 d n : ℝ) ≤ ((d * (3000 * n ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3.trans (le_of_eq (by ring))

theorem dyadicDepth_le_linear {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) : (binaryPrecision A x : ℝ) ≤ (4 * A + 25) * x := by
  have g1 := dyadicDepth_le_log_bound hA hx
  have g2 : Real.logb 2 x ≤ 2 * x := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith
  have hLogbBound : (2 * A + 7) * Real.logb 2 x ≤ (2 * A + 7) * (2 * x) :=
    mul_le_mul_of_nonneg_left g2 (by linarith)
  nlinarith

theorem two_pow_depth_div_le_sq {A x S : ℝ} {n : ℕ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hS : x ^ (2 * A + 7) ≤ S)
    (hThirtyTwoLeS : 32 ≤ S) (hn : 1 ≤ (n : ℝ)) : (2 : ℝ) ^ binaryPrecision A x / (64 * n) ≤ S ^ 2 := by
  have g1 := pow_dyadicDepth_upper hA hx
  rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ binaryPrecision A x ≤ 2 ^ 11 * S := by linarith
  have h2 : 2 ^ 11 * S ≤ 64 * S ^ 2 := by nlinarith
  have h3 : 64 * S ^ 2 ≤ S ^ 2 * (64 * n) := by nlinarith [sq_nonneg S]
  linarith

theorem heightBudget_add_le {d n : ℕ} {a termVal S h ν baseTerm eL x P errOne A : ℝ} (hd : 1 ≤ (d : ℝ))
    (hn : 1 ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) (hx : 1 ≤ x) (hxS : x ≤ S) (hPx : P * x ^ 7 ≤ S)
    (hP : 1 ≤ P) (ha0 : 0 < a) (hALeOne : a ≤ 1) (hInvAux5 : 1 / a ≤ P) (hKeyBound : 0 ≤ termVal)
    (hTermBound8 : termVal ≤ h * (P * x ^ 4) * errOne) (hErrOneNonneg : 0 ≤ errOne) (hh : 1 ≤ h) (hNuNonneg6 : 0 ≤ ν)
    (hν : ν ^ 2 ≤ 2000 * d * n ^ 4) (hELNonneg2 : 0 ≤ eL) (hELLeOne2 : eL ≤ 1) (hA : 0 ≤ A)
    (hE : 3000 * d * errOne + |baseTerm| * (4000 * d + 50) + 2 * |baseTerm| + 3 + (4 * A + 25) ≤ x) :
    heightBudget5 d n a termVal S h ν baseTerm eL + binaryPrecision A x * S ^ 46 ≤ h * S ^ 48 := by
  have hS1 : 1 ≤ S := le_trans hx hxS
  have hS0 : 0 ≤ S := by linarith
  have hhNonneg : 0 ≤ h := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hPXSixthLeS : P * x ^ 6 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have hPx4LeS : P * x ^ 4 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have hPLeS : P ≤ S := le_trans (le_mul_of_one_le_right hP0 (one_le_pow₀ hx)) hPx
  have hS47Nonneg : 0 ≤ S ^ 47 := by positivity
  have p1 : (stageCount2 d n : ℝ) * (a * termVal) ≤ 3000 * d * errOne * h * S ^ 47 := by
    have a1 : a * termVal ≤ termVal := mul_le_of_le_one_left hKeyBound hALeOne
    have a2 : 0 ≤ a * termVal := mul_nonneg ha0.le hKeyBound
    have a0 : (stageCount2 d n : ℝ) ≤ 3000 * d * x ^ 2 := by
      have b1 := stageCount_le d n
      have b2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hnx 2
      have first_index_card_le_two_pow_T : 3000 * (d : ℝ) * n ^ 2 ≤ 3000 * d * x ^ 2 :=
        mul_le_mul_of_nonneg_left b2 (by positivity)
      linarith
    have a3 : (stageCount2 d n : ℝ) * (a * termVal) ≤ 3000 * d * x ^ 2 * (h * (P * x ^ 4) * errOne) :=
      mul_le_mul a0 (le_trans a1 hTermBound8) a2 (by positivity)
    have hSquareLower : P * x ^ 6 ≤ S ^ 47 := le_trans hPXSixthLeS (le_self_pow₀ hS1 (by norm_num))
    have hRegroup : 3000 * d * x ^ 2 * (h * (P * x ^ 4) * errOne) = (3000 * d * errOne * h) * (P * x ^ 6) := by ring
    have hPx6Le : (3000 * d * errOne * h) * (P * x ^ 6) ≤ (3000 * d * errOne * h) * S ^ 47 :=
      mul_le_mul_of_nonneg_left hSquareLower (by positivity)
    linarith
  have p2 : S ^ 30 + S ^ 31 + S ^ 40 ≤ 3 * (h * S ^ 47) := by
    have b1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have b2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have first_index_card_le_two_pow_T : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have hS47LeH : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left hS47Nonneg hh
    linarith
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ (4000 * d + 50) * x ^ 4 := by
    have c1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) hnx 4
    have c2 : 1 ≤ x ^ 4 := one_le_pow₀ hx
    have hPowBound30 : (ν + 3 * eL + 2) ^ 2 ≤ (ν + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hSqBound10 : (ν + 5) ^ 2 ≤ 2 * ν ^ 2 + 50 := by nlinarith [sq_nonneg (ν - 5)]
    have hScaledLe10 : 2000 * (d : ℝ) * n ^ 4 ≤ 2000 * d * x ^ 4 := mul_le_mul_of_nonneg_left c1 (by positivity)
    have e : (4000 * (d : ℝ) + 50) * x ^ 4 = 2 * (2000 * d * x ^ 4) + 50 * x ^ 4 := by ring
    linarith
  have hy1 : 1 ≤ 2 * h * S ^ 5 / a := by
    rw [le_div_iff₀ ha0]
    have : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le hh this
    linarith
  have hBracketNonneg : 0 ≤ h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) := by
    have := Real.log_nonneg hy1
    positivity
  have hDivLe : h / a ≤ h * P := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hInvAux5 hhNonneg
  have hBracketLe : h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤
      (4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47) := by
    have c2 : h / a * (ν + 3 * eL + 2) ^ 2 ≤ h * P * ((4000 * d + 50) * x ^ 4) :=
      mul_le_mul hDivLe hq (by positivity) (by positivity)
    have hPowBound30 : P * x ^ 4 ≤ S ^ 47 := le_trans hPx4LeS (le_self_pow₀ hS1 (by norm_num))
    have hScaledX4Le : h * P * ((4000 * d + 50) * x ^ 4) ≤ (4000 * d + 50) * (h * S ^ 47) := by
      have e : h * P * ((4000 * d + 50) * x ^ 4) = ((4000 * d + 50) * h) * (P * x ^ 4) := by ring
      have e' : (4000 * (d : ℝ) + 50) * (h * S ^ 47) = ((4000 * d + 50) * h) * S ^ 47 := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left hPowBound30 (by positivity)
    have hSqBound10 : Real.log (2 * h * S ^ 5 / a) ≤ 2 * h * S ^ 5 * P := by
      have l1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * h * S ^ 5 / a)
      have e : 2 * h * S ^ 5 / a = 2 * h * S ^ 5 * (1 / a) := by ring
      have hLogRatioLe6 : 2 * h * S ^ 5 * (1 / a) ≤ 2 * h * S ^ 5 * P :=
        mul_le_mul_of_nonneg_left hInvAux5 (by positivity)
      linarith
    have hScaledLe10 : S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤ S ^ 5 * (2 * h * S ^ 5 * P) :=
      mul_le_mul_of_nonneg_left hSqBound10 (by positivity)
    have hS10PLe : S ^ 10 * P ≤ S ^ 47 := by
      have l1 : S ^ 10 * P ≤ S ^ 10 * S := mul_le_mul_of_nonneg_left hPLeS (by positivity)
      have e : S ^ 10 * S = S ^ 11 := by ring
      have hLogRatioLe6 : S ^ 11 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    have hLogArgEq : S ^ 5 * (2 * h * S ^ 5 * P) = (2 * h) * (S ^ 10 * P) := by ring
    have hLogArgLe : (2 * h) * (S ^ 10 * P) ≤ (2 * h) * S ^ 47 := mul_le_mul_of_nonneg_left hS10PLe (by positivity)
    have e2 : 2 * (h * S ^ 47) = (2 * h) * S ^ 47 := by ring
    linarith
  have hGateTermLe : baseTerm * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) ≤
      |baseTerm| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self baseTerm) hBracketNonneg)
      (mul_le_mul_of_nonneg_left hBracketLe (abs_nonneg _))
  have hCountTermLe : (binaryPrecision A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * (h * S ^ 47) := by
    have hLogbBound := dyadicDepth_le_linear hA hx
    have hXS46Le : x * S ^ 46 ≤ h * S ^ 47 := by
      have l1 : x * S ^ 46 ≤ S * S ^ 46 := mul_le_mul_of_nonneg_right hxS (by positivity)
      have e : S * S ^ 46 = S ^ 47 := by ring
      have hLogRatioLe6 : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left hS47Nonneg hh
      linarith
    have l1 : (binaryPrecision A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * x * S ^ 46 :=
      mul_le_mul_of_nonneg_right hLogbBound (by positivity)
    have e : (4 * A + 25) * x * S ^ 46 = (4 * A + 25) * (x * S ^ 46) := by ring
    have hLogRatioLe6 : (4 * A + 25) * (x * S ^ 46) ≤ (4 * A + 25) * (h * S ^ 47) :=
      mul_le_mul_of_nonneg_left hXS46Le (by linarith)
    linarith
  have hTotalEq : heightBudget5 d n a termVal S h ν baseTerm eL = stageCount2 d n * (a * termVal) + S ^ 30 + S ^ 31 +
      baseTerm * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) + S ^ 40 := rfl
  have hTotalLe : 3000 * d * errOne * h * S ^ 47 + 3 * (h * S ^ 47) +
      |baseTerm| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) + (4 * A + 25) * (h * S ^ 47) =
      (3000 * d * errOne + |baseTerm| * (4000 * d + 50) + 2 * |baseTerm| + 3 + (4 * A + 25)) * (h * S ^ 47) := by ring
  have l1 : (3000 * d * errOne + |baseTerm| * (4000 * d + 50) + 2 * |baseTerm| + 3 + (4 * A + 25)) * (h * S ^ 47) ≤
      S * (h * S ^ 47) := mul_le_mul_of_nonneg_right (le_trans hE hxS) (by positivity)
  have e2 : S * (h * S ^ 47) = h * S ^ 48 := by ring
  rw [hTotalEq]
  linarith

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

/- Reading edition
Verifies a suite of asymptotic polynomial, logarithmic, and power-growth inequalities for
the auxiliary scale Z determined by a prime base q0 in the prescribed window around x.
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaleBoundZ_asymptotic_bounds (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (coeff9 B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y supportedSet q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → supportedSet ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ primeBaseExponent a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ primeBaseExponent a cH →
      scaleBoundZ d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ scaleBoundZ d q₀ x a ∧
      x ≤ scaleBoundZ d q₀ x a ∧ supportedSet ^ 10 ≤ scaleBoundZ d q₀ x a ∧ Real.log lo ≤ Real.sqrt (scaleBoundZ d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (scaleBoundZ d q₀ x a) ∧ 10 * |coeff9| * max supportedSet 1 ≤ scaleBoundZ d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ scaleBoundZ d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ scaleBoundZ d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ scaleBoundZ d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ scaleBoundZ d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := primeBaseExponent a cH with hCEq
  have hEightyLeC : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [hCEq, primeBaseExponent]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg coeff9
  set T : ℝ := 4 * |B| + 50 * |coeff9| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y supportedSet q q₀ hlo hLoBound hY hcLarge hXAux hq hQZeroLower4 hQZeroUpper => ?_⟩
  have hTenLeT : 10 ≤ T := by linarith
  have hTLeFourth : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hTLeX : T ≤ x := le_trans hTLeFourth hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hHundredLeX : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hTenLeT 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have hTNonneg : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have hFourthPow : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hBigTLeT : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [hFourthPow]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) hTNonneg h4
  have hTenLeSmallT : 10 ≤ t := le_trans hTenLeT hBigTLeT
  have hLogLe : Real.log x ≤ 4 * t := by
    rw [← hFourthPow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have hLogNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogXLeSubOne : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hSqrtXEqTSq : Real.sqrt x = t ^ 2 := by
    rw [← hFourthPow, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC hQZeroLower4
  have hOneLeQ0 : (1 : ℝ) ≤ q₀ := by linarith
  have hTwoLeQ0 : (2 : ℝ) ≤ q₀ := by linarith
  have hQ0Pos : (0 : ℝ) < q₀ := by linarith
  have hXPowNonneg : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hXLePow : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hOneLeQZeroPow : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ hOneLeQ0
  have hDefEq : scaleBoundZ d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have hXLeBound : x ≤ scaleBoundZ d q₀ x a :=
    le_trans hXLePow (by rw [hDefEq]; exact le_mul_of_one_le_left hXPowNonneg hOneLeQZeroPow)
  have hQPowLe : (q₀ : ℝ) ^ (10 * d) ≤ scaleBoundZ d q₀ x a := by
    rw [hDefEq]; exact le_mul_of_one_le_right (by positivity) hxa
  have hTSqLeSqrt : t ^ 2 ≤ Real.sqrt (scaleBoundZ d q₀ x a) := by
    rw [← hSqrtXEqTSq]; exact Real.sqrt_le_sqrt hXLeBound
  have hBt : 4 * |B| ≤ t := by linarith
  have hBLogLe : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogNonneg
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left hLogLe hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt hTNonneg
    linarith
  have hLogLoLeLogY : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) hLoBound
  have hLogLoNonneg : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : scaleBoundZ d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have hQZeroPowBound : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ hQ0Pos.le hQZeroUpper _
    have hPowSplit : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have hExpSum : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [hCEq, primeBaseExponent]
      push_cast
      linarith
    calc scaleBoundZ d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right hQZeroPowBound hXPowNonneg
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hPowSplit hXPowNonneg
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hExpSum
  have hScaledLe : 10 * |coeff9| * max supportedSet 1 ≤ scaleBoundZ d q₀ x a := by
    have hm : max supportedSet 1 ≤ 1 + 4 * t := by
      rcases le_or_gt supportedSet 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : supportedSet ≤ supportedSet ^ 10 := by
          calc supportedSet = supportedSet ^ 1 := (pow_one _).symm
            _ ≤ supportedSet ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |coeff9| ≤ t := by linarith
    have h1 : 10 * |coeff9| * max supportedSet 1 ≤ 10 * |coeff9| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |coeff9| * 1 ≤ |coeff9| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |coeff9| * t ≤ t * t := mul_le_mul_of_nonneg_right hct hTNonneg
    have h4 : t * t ≤ x := by
      rw [← hFourthPow]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [hTenLeSmallT]
      have hMulLe := mul_le_mul_of_nonneg_left h5 (mul_nonneg hTNonneg hTNonneg)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have hLoPos2 : 0 < lo := by linarith
    have hQPowPos : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos hQ0Pos _
    have hLoCubePos : 0 < lo ^ 3 := pow_pos hLoPos2 3
    rw [← Real.log_le_log_iff (mul_pos hQPowPos hLoCubePos) hq, Real.log_mul hQPowPos.ne' hLoCubePos.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log hQ0Pos hQZeroUpper
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left hLogLe (by linarith)
      linarith
    have hLogQNonneg : 0 ≤ Real.log q₀ := Real.log_nonneg hOneLeQ0
    have hLogLoLe : Real.log lo ≤ t ^ 2 := by linarith
    have hLinLeSq : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 hTNonneg
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn hLogQNonneg
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have hXSuccNonneg : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt hXSuccNonneg
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← hFourthPow]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [hTenLeSmallT]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have hTwoMulLe : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have hQTenLe : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ scaleBoundZ d q₀ x a := by
    rw [hDefEq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeQ0 (by omega)) hXPowNonneg
  have hQSqPowLe : ((q₀ : ℝ) ^ 2) ^ d ≤ scaleBoundZ d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeQ0 (by omega)) hQPowLe
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ scaleBoundZ d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self4 d
    have hDLeTwoPow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans hDLeTwoPow (pow_le_pow_left₀ (by norm_num) hTwoLeQ0 d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ hOneLeQ0 (by omega)
      _ ≤ scaleBoundZ d q₀ x a := hQPowLe
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ scaleBoundZ d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos hQ0Pos 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ hOneLeQ0 (by omega)
    linarith
  refine ⟨hE, by linarith, hXLeBound, by linarith, by linarith, by linarith, hScaledLe, by linarith, hxq, hQTenLe, hQSqPowLe,
    h12, h13, hlast⟩

end ZetaTheory.PrimeScaleAux

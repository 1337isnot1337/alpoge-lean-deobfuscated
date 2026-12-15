/- Reading edition
Proves elementary inequalities, including log(1+θ) ≤ 1+Z^m, log² h ≤ 16√h, and absorption
of a squared logarithmic error term by a sufficiently large parameter h.
-/

module

public import P.Zeta.P.PrimeLogSumEstimates

@[expose] public section

noncomputable section

namespace ZetaTheory

theorem log_one_add_le_one_add_pow {θ Z : ℝ} {m : ℕ} (hDataZ : 0 ≤ Z) (hThetaNonneg6 : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg hDataZ m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem log_sq_le_sixteen_sqrt {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hRSqEqSqrt : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have hRFourEq : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hRSqEqSqrt, Real.sq_sqrt h0]
  have hLogBound28 : Real.log h = 4 * Real.log r := by
    rw [← hRFourEq, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have hLogHNonneg2 : 0 ≤ Real.log h := Real.log_nonneg hh
  have hLogRNonneg : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [hLogBound28]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [hRSqEqSqrt]

theorem large_h_absorbs_log_error (C Z h θ x s supportedSet : ℝ) (m : ℕ) (hDataZ : 100 ≤ Z) (hScaledAbsCLeZ : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (hxLeZ : x ≤ Z) (hThetaNonneg6 : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (hAbsCoeffLeZ : |supportedSet| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (hWitness : x ^ 6 * s ≤ Z) :
    C * supportedSet * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have hOneLeZ : 1 ≤ Z := by linarith
  have hZPos : 0 < Z := by linarith
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeZ) hh
  have hHPos : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have hLogBound28 : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hLogZLeZ : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos hZPos; linarith
  have hLogXLeZ : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hThetaEstimate := log_one_add_le_one_add_pow hZPos.le hThetaNonneg6 hθ
  have hXSixSNonneg : 0 ≤ x ^ 6 * s := by positivity
  have hLogSumBound : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg hThetaNonneg6 (mul_nonneg hHPos.le hXSixSNonneg)
      have t2 := mul_le_mul_of_nonneg_left hOneLeH hThetaNonneg6
      rw [mul_one] at t2
      linarith
    have hLogOneAddXSixSLe : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have hLogZNonneg : 0 ≤ Real.log Z := Real.log_nonneg hOneLeZ
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogOneAddThetaNonneg : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have hLogSumNonneg : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  set M : ℝ := Z ^ (m + 1) with hM
  have hZLeM : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ hOneLeZ (by omega)
  have hZPowLeM : Z ^ m ≤ M := pow_le_pow_right₀ hOneLeZ (by omega)
  have hM1 : 1 ≤ M := le_trans hOneLeZ hZLeM
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at hLogBound28 ⊢
  have hLambdaNonneg : 0 ≤ Λ := by rw [hLogBound28]; positivity
  have hLambdaUpper : Λ ≤ Real.log h + 26 * M := by rw [hLogBound28]; linarith
  have hLambdaSqLe : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ hLambdaNonneg hLambdaUpper 2
    have h2 := log_sq_le_sixteen_sqrt hOneLeH
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have hCoeffZPowBound : C * supportedSet * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * supportedSet * Z ^ 20 ≤ |C * supportedSet * Z ^ 20| := le_abs_self _
      _ = |C| * |supportedSet| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have hLambdaSqNonneg : 0 ≤ Λ ^ 2 := sq_nonneg _
  have hLambdaSqProductBound : C * supportedSet * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * supportedSet * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right hCoeffZPowBound hLambdaSqNonneg
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ ≤ h := hh
  have hAbsCNonneg : 0 ≤ |C| := abs_nonneg C
  have hCoeffPowLe : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ hOneLeZ (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have hSqrtMulSelf : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hHPos.le
  have hSqrtTermLeHalf : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have hSqrtHNonneg : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans hCoeffPowLe hsq) hSqrtHNonneg
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have hZPowLeH : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ hOneLeZ (by omega)) hh
  have hZLeZPow : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ hOneLeZ (by omega)
  have hZPowSplit : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have hMSqTermAddTenLeHalf : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have hLargeCoeffLe : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← hZPowSplit] at hLargeCoeffLe
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith

end ZetaTheory

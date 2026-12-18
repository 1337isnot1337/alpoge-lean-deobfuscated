/- Reading edition
Proves `r - 1 ≤ Real.exp (-x) * r` for `0 ≤ x` with `x * |r| ≤ 1`. For
`0 < κ` and `0 ≤ A`, it chooses a positive tolerance such that the stated
cross term is at most `κ / 4 * B ^ 2` whenever `Z` and `Z'` satisfy the stated
bounds. It also chooses `0 < ε < 1 / 8`, `0 < δ`, and `1 ≤ tLower` such that
for every `T ≥ tLower`, `1 ≤ 2 * ε * T` and the stated error expression is
strictly less than a constant multiple of
`logScaleBound (2 * ε * T) T ^ 2`.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions

@[expose] public section

namespace ZetaTheory

theorem sub_one_le_exp_neg_mul {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem exists_constant_cross_term_small {κ : ℝ} (hκ : 0 < κ) (A baseCoeff : ℝ) (hA : 0 ≤ A) : ∃ tolerance : ℝ, 0 < tolerance ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (baseCoeff * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (tolerance / 4 * B ^ 2) + 2 * ENNReal.ofReal (tolerance / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max baseCoeff 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have hsPos : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsScaledLeKappa : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' hZLe hZ' => ?_⟩
  have hBSqNonneg : 0 ≤ B ^ 2 := sq_nonneg B
  have hZRealLeKBSq : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact hZLe.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hBSqNonneg))
  have hZRealBound : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have hZPrimeRealNonneg : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul hZRealLeKBSq hZRealBound hZPrimeRealNonneg (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA hsPos.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK hsPos.le
    have hMulBound28 : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 hBSqNonneg

theorem exists_parameters_strict_inequality {κ : ℝ} (hκ : 0 < κ) (baseCoeff A C1 linCoeff : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ tLower : ℝ, 1 ≤ tLower ∧ ∀ T : ℝ, tLower ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * baseCoeff * (logScaleBound (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + linCoeff * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * logScaleBound (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have hkPos : 0 < k := by positivity
  set logScale := (|A| * |C1| + 3) / k + 3 with hLBound
  have hThreeLe4 : 3 ≤ logScale := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have hLinearLeQuadratic : |A| * |C1| * logScale + 3 ≤ k * logScale ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * logScale := by
      rw [hLBound, mul_add, mul_div_cancel₀ _ hkPos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ logScale)
    nlinarith
  have hFiveLtExpScale : 5 < Real.exp logScale := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ logScale by linarith)
    nlinarith
  have hExpScaleSubOneNeZero : Real.exp logScale - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp logScale - 1)) with hε
  have hEpsilonPos : 0 < ε := by
    have : 0 < Real.exp logScale - 1 := by linarith
    positivity
  have hEpsilonLtEighth : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp logScale := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = logScale := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp logScale) with hδ
  have hDeltaPos : 0 < δ := by positivity
  set M := |c * baseCoeff| * (logScale + 1) + |A| * (1 + |C1|) + |linCoeff| with hM
  have hMNonneg : 0 ≤ M := by positivity
  refine ⟨ε, hEpsilonPos, hEpsilonLtEighth, δ, hDeltaPos, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have hTPos : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with huDef2
  have hTDivUZeroEq : T / u0 = 1 / (2 * ε) := by
    rw [huDef2]
    field_simp
  have hB : logScaleBound u0 T = u0 * logScale := by
    unfold logScaleBound
    rw [hTDivUZeroEq, hL]
  rw [hB, hL, he1]
  have hOneLeUZero : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp logScale = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have hAScaledUZeroSqLeUZeroSq : A * (u0 ^ 2 * (δ * Real.exp logScale)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * baseCoeff * (u0 * logScale + u0) ≤ |c * baseCoeff| * ((logScale + 1) * u0) := by
    rw [show c * baseCoeff * (u0 * logScale + u0) = c * baseCoeff * ((logScale + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * logScale)) ≤ |A| * (u0 ^ 2 * (|C1| * logScale)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hAMulLeAbsAMul : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hLinCoeffUZeroLeAbsMul : linCoeff * u0 ≤ |linCoeff| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hScaledLinearLeQuadratic : (|A| * |C1| * logScale + 3) * u0 ^ 2 ≤ k * (u0 * logScale) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hLinearLeQuadratic (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have hMulBound28 : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le hOneLeUZero hOneLeUZero
    linarith
  linarith

end ZetaTheory

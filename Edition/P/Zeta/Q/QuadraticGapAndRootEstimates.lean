/- Reading edition
Proves elementary square-root comparisons, `gramDefect` upper bounds from a quadratic
gap, and power and error estimates bounding a square-root error, its scaled
contribution, and a weighted error by a multiple of `τ`, under explicit parameter
constraints. Note `hSqNonneg2`, `hSqExpand`, and `hTPowNonneg6` each bind different
facts in different proofs, not only the fact their names state. `hCardNe2` binds
nonnegativity facts, with no cardinality and no disequality. `hLowerBound4` states an
upper bound. One use of `hkPrimeNeZero` binds only `0 ≤ k'`, which does not give
`k' ≠ 0`.
-/

module

public import Mathlib

@[expose] public section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates

theorem self_le_sqrt_of_unit_interval {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have hs : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem sqrt_le_self_of_one_le3 {x : ℝ} (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x := Real.sqrt_sq (by linarith)

theorem gram_defect_le_sq_gap_add_error {k : ℕ} (hk : 1 ≤ k) {t P P' E₁ E₂ η' gramDefect : ℝ} (ht : 0 ≤ t) (hP' : 0 ≤ P')
    (hPLe : P' ≤ P) (hE1Nonneg : 0 ≤ E₁) (hE2Nonneg : 0 ≤ E₂) (hη : 0 ≤ η') (hStepLeEta : k * t * (P' - E₂) ≤ η')
    (hBoundLe : gramDefect ≤ (k * (t * (P + E₁)) - η') * η' + (k * (t * (P + E₁)) - η') ^ 2 / (2 * k)) :
    gramDefect ≤ (k * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 + (k * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 ≤ P := hP'.trans hPLe
  have hKTNonneg : 0 ≤ (k : ℝ) * t := by positivity
  have hMulAssoc : (k : ℝ) * (t * (P + E₁)) = k * t * (P + E₁) := by ring
  rw [hMulAssoc] at hBoundLe
  have hProdNonneg : 0 ≤ (k : ℝ) * t * (P + E₁) := by positivity
  rcases le_or_gt ((k : ℝ) * t * (P + E₁)) η' with h | h
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ 0 := by
      have e : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) =
          ((k : ℝ) * t * (P + E₁) - η') * ((2 * k - 1) * η' + k * t * (P + E₁)) / (2 * k) := by
        field_simp
        ring
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0 ≤ (2 * (k : ℝ) - 1) * η' := mul_nonneg (by linarith) hη
      linarith
    have h2 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 := by
      have : 0 ≤ P ^ 2 - P' ^ 2 := by nlinarith
      positivity
    have h3 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by positivity
    linarith
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ ((k : ℝ) * t * (P + E₁) - η') ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have h3 : ((k : ℝ) * t) ^ 2 * (P' ^ 2 - 2 * P * E₂) ≤ η' ^ 2 := by
      rcases le_or_gt E₂ P' with h4 | h4
      · have h5 : 0 ≤ (k : ℝ) * t * (P' - E₂) := mul_nonneg hKTNonneg (by linarith)
        have hSqLe : ((k : ℝ) * t * (P' - E₂)) ^ 2 ≤ η' ^ 2 := pow_le_pow_left₀ h5 hStepLeEta 2
        have h7 : P' ^ 2 - 2 * P * E₂ ≤ (P' - E₂) ^ 2 := by nlinarith
        have hMulSq := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith
      · have h7 : P' ^ 2 - 2 * P * E₂ ≤ 0 := by nlinarith
        have hMulSq := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith [sq_nonneg η']
    have hSqExpand2 : ((k : ℝ) * t * (P + E₁)) ^ 2 = ((k : ℝ) * t) ^ 2 * (P + E₁) ^ 2 := by ring
    nlinarith

theorem sq_sqrt_sub_le_max_zero_sub {S S' : ℝ} (hSqrtRatio : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') :
    Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 ≤ max 0 (S - S') := by
  rcases le_or_gt 0 S' with hS' | hS'
  · rcases le_or_gt 0 S with hS | hS
    · rw [Real.sq_sqrt hS, Real.sq_sqrt hS']
      exact le_max_right _ _
    · rw [Real.sqrt_eq_zero'.2 hS.le, Real.sq_sqrt hS']
      calc (0 : ℝ) ^ 2 - S' ≤ 0 := by nlinarith
        _ ≤ max 0 (S - S') := le_max_left _ _
  · have h0 : Real.sqrt S' = 0 := Real.sqrt_eq_zero'.2 hS'.le
    have h1 : Real.sqrt S = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg _)
    calc Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 = 0 := by rw [h0, h1]; ring
      _ ≤ max 0 (S - S') := le_max_left _ _

theorem gram_defect_upper_bound {k : ℕ} (hk : 1 ≤ k) {t S S' E₁ E₂ η' gramDefect Q : ℝ} (ht : 0 ≤ t) (hE1Nonneg : 0 ≤ E₁)
    (hE2Nonneg : 0 ≤ E₂) (hη : 0 ≤ η') (hStepLeEta : k * t * (Real.sqrt S' - E₂) ≤ η')
    (hBoundLe : gramDefect ≤ (k * (t * (Real.sqrt S + E₁)) - η') * η' + (k * (t * (Real.sqrt S + E₁)) - η') ^ 2 / (2 * k))
    (hSqrtRatio : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S)
    (hGapLe : k * t * (S - S') / 2 ≤ Q) (hQ : 0 ≤ Q) :
    gramDefect ≤ k * t * Q + (k * t) ^ 2 * (Real.sqrt S * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have h1 := gram_defect_le_sq_gap_add_error hk ht (Real.sqrt_nonneg _) hle hE1Nonneg hE2Nonneg hη hStepLeEta hBoundLe
  have h2 := sq_sqrt_sub_le_max_zero_sub hSqrtRatio
  have hl : 0 ≤ (k : ℝ) * t := by positivity
  have h4 : (k : ℝ) * t * max 0 (S - S') / 2 ≤ Q := by
    rcases le_total (S - S') 0 with h | h
    · rw [max_eq_left h]; simpa using hQ
    · rw [max_eq_right h]; exact hGapLe
  have h3 : ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2 ≤ k * t * Q := by
    calc ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2
        ≤ ((k : ℝ) * t) ^ 2 * max 0 (S - S') / 2 := by gcongr
      _ = k * t * ((k * t) * max 0 (S - S') / 2) := by ring
      _ ≤ k * t * Q := by gcongr
  linarith

theorem expand_error_div_scale {q M k' T h ϖ t s : ℝ} (hk' : k' ≠ 0) (hT : T ≠ 0) :
    q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k' =
      q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T)) := by
  field_simp
  ring

theorem sq_div_scale_le_sq_pow_fifteen {u k' h : ℝ} (hu : 0 < u) (hKLower13 : u ^ 30 / 4 ≤ k') :
    h ^ 2 / k' ≤ (2 * h / u ^ 15) ^ 2 := by
  have hkPrimeNeZero : 0 < k' := lt_of_lt_of_le (by positivity) hKLower13
  calc h ^ 2 / k' ≤ h ^ 2 / (u ^ 30 / 4) := div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) hKLower13
    _ = (2 * h / u ^ 15) ^ 2 := by field_simp; ring

theorem cubic_tail_le_sq_pow_fifty {u M k' T t s : ℝ} (hu1 : 1 ≤ u) (hMLeCube : M ≤ u ^ 3) (hkPrimeNeZero : 0 ≤ k')
    (hLowerBound4 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (htEqSq : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    M * k' * s ^ 3 + k' * t ^ 2 / T ≤ (2 * t / u ^ 50) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e1 : M * k' * s ^ 3 ≤ t ^ 2 / u ^ 100 := by
    rw [le_div_iff₀ (by positivity), htEqSq]
    have hMk : M * k' ≤ u ^ 33 := by
      calc M * k' ≤ u ^ 3 * u ^ 30 := mul_le_mul hMLeCube hLowerBound4 hkPrimeNeZero (by positivity)
        _ = u ^ 33 := by ring
    have hPowLeS2 : u ^ 133 ≤ s := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hs
    calc M * k' * s ^ 3 * u ^ 100 = (M * k') * u ^ 100 * s ^ 3 := by ring
      _ ≤ u ^ 33 * u ^ 100 * s ^ 3 := by gcongr
      _ = u ^ 133 * s ^ 3 := by ring
      _ ≤ s * s ^ 3 := by gcongr
      _ = (s ^ 2) ^ 2 := by ring
  have e2 : k' * t ^ 2 / T ≤ t ^ 2 / u ^ 100 := by
    rw [hT, div_le_div_iff₀ (by positivity) (by positivity)]
    calc k' * t ^ 2 * u ^ 100 ≤ u ^ 30 * t ^ 2 * u ^ 100 := by gcongr
      _ = t ^ 2 * u ^ 130 := by ring
      _ ≤ t ^ 2 * u ^ 3000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have hSqExpand : (2 * t / u ^ 50) ^ 2 = 4 * (t ^ 2 / u ^ 100) := by field_simp; ring
  have hSqNonneg2 : 0 ≤ t ^ 2 / u ^ 100 := by positivity
  rw [hSqExpand]
  linarith

theorem sqrt_le_mul_sum_of_le_mul_sum_sq {X q M a₁ a₂ a₃ : ℝ} (hQNonneg : 0 ≤ q) (hMNonneg : 0 ≤ M) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (hX : X ≤ q * M * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) :
    Real.sqrt X ≤ Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃) := by
  have hsum : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (a₁ + a₂ + a₃) ^ 2 := by
    have := mul_nonneg h₁ h₂
    have := mul_nonneg h₁ h₃
    have := mul_nonneg h₂ h₃
    have e : (a₁ + a₂ + a₃) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 2 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) := by ring
    linarith
  have hXLe : X ≤ (Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hQNonneg, Real.sq_sqrt hMNonneg]
    exact le_trans hX (mul_le_mul_of_nonneg_left hsum (mul_nonneg hQNonneg hMNonneg))
  calc Real.sqrt X ≤ Real.sqrt ((Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2) := Real.sqrt_le_sqrt hXLe
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrt_main_term_le_quarter {q k h ϖ t : ℝ} (hQNonneg : 0 ≤ q) (hϖ : 0 ≤ ϖ) (ht : 0 ≤ t) (hqKVarpiLeOne : q * k * ϖ ≤ 1)
    (hhk : 16 * h ≤ k * t) : Real.sqrt q * Real.sqrt (t * h * ϖ) ≤ t / 4 := by
  rw [← Real.sqrt_mul hQNonneg]
  have hSqExpand := mul_le_mul_of_nonneg_left hhk (mul_nonneg (mul_nonneg hQNonneg ht) hϖ)
  have hSqNonneg2 := mul_le_mul_of_nonneg_left hqKVarpiLeOne (sq_nonneg t)
  have e : q * (t * h * ϖ) ≤ (t / 4) ^ 2 := by
    have hRearrange : q * t * ϖ * (k * t) = t ^ 2 * (q * k * ϖ) := by ring
    have hRearrange2 : q * t * ϖ * (16 * h) = 16 * (q * (t * h * ϖ)) := by ring
    have hQuarterSq : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
    linarith
  calc Real.sqrt (q * (t * h * ϖ)) ≤ Real.sqrt ((t / 4) ^ 2) := Real.sqrt_le_sqrt e
    _ = t / 4 := Real.sqrt_sq (by positivity)

theorem scaled_h_error_le_quarter {u h t : ℝ} (hu1 : 1 ≤ u) (ht : 0 ≤ t) (hh : 16 * h ≤ u ^ 3 * t) :
    u * (2 * h / u ^ 15) ≤ t / 4 := by
  have hu0 : 0 < u := by linarith
  have e : u * (2 * h / u ^ 15) = 2 * u * h / u ^ 15 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * u)
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 4 ≤ 15)) ht
  have hTPowNonneg6 : 0 ≤ t * u ^ 15 := by positivity
  have hFactor27 : 2 * u * (u ^ 3 * t) = 2 * (t * u ^ 4) := by ring
  have hRingEq : 2 * u * (16 * h) = 16 * (2 * u * h) := by ring
  linarith

theorem scaled_t_error_le_quarter {u t : ℝ} (hu : 100 ≤ u) (ht : 0 ≤ t) : u * (2 * t / u ^ 50) ≤ t / 4 := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e : u * (2 * t / u ^ 50) = 2 * u * t / u ^ 50 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 : 8 * u ≤ u ^ 2 := by nlinarith
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 2 ≤ 50)) ht
  have hTPowNonneg6 := mul_le_mul_of_nonneg_left f1 ht
  have hFactor27 : t * (8 * u) = 4 * (2 * u * t) := by ring
  linarith

theorem weighted_power_errors_le {u k h t : ℝ} (hu : 100 ≤ u) (hCardNe2 : 0 ≤ k) (hku : k ≤ u ^ 3) (h0 : 0 ≤ h) (ht : 0 ≤ t) :
    k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50) ≤ 2 * ((k * t + h) / u ^ 10) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hkHLe : k * (2 * h / u ^ 15) ≤ h / u ^ 10 := by
    have e : k * (2 * h / u ^ 15) = 2 * k * h / u ^ 15 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have f1 : 2 * u ^ 13 ≤ u ^ 15 := by
      have e2 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u ^ 2 by nlinarith) (pow_pos hu0 13).le
      linarith
    calc 2 * k * h * u ^ 10 ≤ 2 * u ^ 3 * h * u ^ 10 := by gcongr
      _ = h * (2 * u ^ 13) := by ring
      _ ≤ h * u ^ 15 := mul_le_mul_of_nonneg_left f1 h0
  have hkTLe : k * (2 * t / u ^ 50) ≤ 2 * k * t / u ^ 10 := by
    have e : k * (2 * t / u ^ 50) = 2 * k * t / u ^ 50 := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
  have hsplit : 2 * ((k * t + h) / u ^ 10) = h / u ^ 10 + 2 * k * t / u ^ 10 + h / u ^ 10 := by ring
  have hDivNonneg : 0 ≤ h / u ^ 10 := by positivity
  linarith

theorem sqrt_error_and_weighted_error_le {q u M k k' T h ϖ t s : ℝ} (hQNonneg : 0 ≤ q) (hQLeU : q ≤ u) (hqKVarpiLeOne : q * k * ϖ ≤ 1)
    (hϖ : 0 ≤ ϖ) (hu : 100 ≤ u) (hM1 : 1 ≤ M) (hMLeCube : M ≤ u ^ 3) (hOneLeK : 1 ≤ k) (hku : k ≤ u ^ 3)
    (hKLower13 : u ^ 30 / 4 ≤ k') (hLowerBound4 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (h0 : 0 ≤ h)
    (hhk : 16 * h ≤ k * t) (htEqSq : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        t * Real.sqrt M ∧
      k * Real.sqrt M *
          Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have htNonneg : 0 ≤ t := by rw [htEqSq]; positivity
  have hkPrimeNeZero : 0 < k' := lt_of_lt_of_le (by positivity) hKLower13
  have hMNonneg : 0 ≤ M := by linarith
  have hTNeZero : T ≠ 0 := by rw [hT]; positivity
  rw [expand_error_div_scale hkPrimeNeZero.ne' hTNeZero]
  have hsq₁ : Real.sqrt (t * h * ϖ) ^ 2 = t * h * ϖ := Real.sq_sqrt (by positivity)
  have h2 := sq_div_scale_le_sq_pow_fifteen (h := h) hu0 hKLower13
  have h3 := cubic_tail_le_sq_pow_fifty hu1 hMLeCube hkPrimeNeZero.le hLowerBound4 hT htEqSq hs
  have hBoundX := sqrt_le_mul_sum_of_le_mul_sum_sq (X := q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T))) hQNonneg hMNonneg
    (Real.sqrt_nonneg (t * h * ϖ)) (by positivity : 0 ≤ 2 * h / u ^ 15) (by positivity : 0 ≤ 2 * t / u ^ 50)
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hQNonneg hMNonneg))
  have hSqrtQLe : Real.sqrt q ≤ u := le_trans (Real.sqrt_le_sqrt hQLeU) (sqrt_le_self_of_one_le3 hu1)
  constructor
  · have hStep := sqrt_main_term_le_quarter hQNonneg hϖ htNonneg hqKVarpiLeOne hhk
    have hh : 16 * h ≤ u ^ 3 * t := le_trans hhk (mul_le_mul_of_nonneg_right hku htNonneg)
    have hEst1 := scaled_h_error_le_quarter hu1 htNonneg hh
    have hEst2 := scaled_t_error_le_quarter hu htNonneg
    have hMulH := mul_le_mul_of_nonneg_right hSqrtQLe (by positivity : 0 ≤ 2 * h / u ^ 15)
    have hMulT := mul_le_mul_of_nonneg_right hSqrtQLe (by positivity : 0 ≤ 2 * t / u ^ 50)
    have hFinal : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) ≤ t := by
      have e : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) =
          Real.sqrt q * Real.sqrt (t * h * ϖ) + Real.sqrt q * (2 * h / u ^ 15) +
            Real.sqrt q * (2 * t / u ^ 50) := by ring
      have e2 : u * (2 * h / u ^ 15) = (2 * h / u ^ 15) * u := by ring
      have hSqExpand : u * (2 * t / u ^ 50) = (2 * t / u ^ 50) * u := by ring
      have hSqNonneg2 : Real.sqrt q * (2 * h / u ^ 15) = (2 * h / u ^ 15) * Real.sqrt q := by ring
      have hRearrange : Real.sqrt q * (2 * t / u ^ 50) = (2 * t / u ^ 50) * Real.sqrt q := by ring
      linarith
    calc _ ≤ Real.sqrt q * Real.sqrt M * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) := hBoundX
      _ = Real.sqrt M * (Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := by ring
      _ ≤ Real.sqrt M * t := mul_le_mul_of_nonneg_left hFinal (Real.sqrt_nonneg _)
      _ = t * Real.sqrt M := by ring
  · have hk := weighted_power_errors_le hu (by linarith) hku h0 htNonneg
    have hCardNe2 : 0 ≤ k * Real.sqrt M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc _ ≤ k * Real.sqrt M * (Real.sqrt q * Real.sqrt M *
            (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := mul_le_mul_of_nonneg_left hBoundX hCardNe2
      _ = Real.sqrt q * (Real.sqrt M * Real.sqrt M) *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by ring
      _ = Real.sqrt q * M *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by
          rw [Real.mul_self_sqrt hMNonneg]
      _ ≤ Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hMNonneg)
          linarith

theorem weighted_error_le_mul_tau {R₀ k L Y e₁ e₂ b w τ : ℝ} (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L) (hY : 0 ≤ Y) (hw : 0 ≤ w)
    (he₁ : e₁ ≤ w) (he₂ : e₂ ≤ w) (hb : b ≤ w + 1) (hτ : R₀ * k ^ 2 * L ≤ τ) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ ≤ 40 * τ * (Y + w + 1) := by
  have hF : 0 ≤ R₀ * k ^ 2 * L := by positivity
  have h0 : 12 * (2 * (Y + e₁) + b) + 4 * e₂ ≤ 40 * (Y + w + 1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left h0 hF
  have h2 := mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ 40 * (Y + w + 1))
  have e1 : R₀ * k ^ 2 * L * (12 * (2 * (Y + e₁) + b) + 4 * e₂) =
      12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ := by ring
  have e2 : τ * (40 * (Y + w + 1)) = 40 * τ * (Y + w + 1) := by ring
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates

/- Reading edition
Derives explicit polynomial bounds for logarithmic costs, inverse power errors and
parameter ratios, and verifies that sufficiently large scales absorb the resulting terms.
-/

module

public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem log_cost_le_polynomial_bound {T β degreeVec R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ degreeVec) (hNLeT : degreeVec ≤ T) (hR : 1 ≤ R) :
    degreeVec * (β * R) + 2000 * degreeVec * (degreeVec * (R + 2)) * Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have hTPos4 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos hTPos4 200
  have hA : degreeVec * (R + 2) ≤ 3 * T * R := by nlinarith
  have hCeilMulRAddTwoPos : 0 < degreeVec * (R + 2) := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have hLogLe : Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  have h2 : 2000 * degreeVec * (degreeVec * (R + 2)) * Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have hCeilProductBound : 2000 * degreeVec * (degreeVec * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul hNLeT hA hCeilMulRAddTwoPos.le (by linarith)
      nlinarith
    exact mul_le_mul hCeilProductBound hLogLe hLogNonneg (by positivity)
  have h3 : degreeVec * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right hNLeT (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have hTLePowTwoHundredThree : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hRLeSq : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul hTLePowTwoHundredThree hRLeSq (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem degree_error_le_large_scale {T β degreeVec R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ degreeVec) (hNLeT : degreeVec ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (degreeVec * (R + 2)) * degreeVec ^ 3 * (degreeVec * (β * R) + 2000 * degreeVec * (degreeVec * (R + 2)) *
      Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hTPos4 : 0 < T := by linarith
  have hA : degreeVec * (R + 2) ≤ 3 * T * R := by nlinarith
  have hCeilEstimate := log_cost_le_polynomial_bound hT hβ hN1 hNLeT hR
  have hCeilCubeLeTCube : degreeVec ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) hNLeT 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have hCeilSumNonneg : 0 ≤ degreeVec * (β * R) + 2000 * degreeVec * (degreeVec * (R + 2)) *
      Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ degreeVec * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (degreeVec * (R + 2)) * degreeVec ^ 3 * (degreeVec * (β * R) + 2000 * degreeVec * (degreeVec * (R + 2)) *
      Real.log (2 * (degreeVec * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
      8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 := by
    gcongr
  refine step.trans (le_trans ?_ hΛ)
  have e : 8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 =
      864024 * (β * T ^ 807 * R ^ 3) := by ring
  have e2 : β * T ^ 810 * R ^ 3 = T ^ 3 * (β * T ^ 807 * R ^ 3) := by ring
  rw [e, e2]
  have h3 : (864024 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
    norm_num at this
    linarith
  have : 0 ≤ β * T ^ 807 * R ^ 3 := by positivity
  nlinarith

theorem inv_pow_190_eq_mul_inv_pow_200 {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem constant_le_pow_of_three_le {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem size_mul_inv_pow_add_inv_pow_bound {T degreeVec : ℝ} (hT : 100 ≤ T) (hNLeT : degreeVec ≤ T) :
    degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have hTPos4 : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have hPowerLowerBound := constant_le_pow_of_three_le hT (k := 10) (by norm_num)
  rw [inv_pow_190_eq_mul_inv_pow_200 hTPos4]
  refine ⟨?_, ?_⟩
  · have : degreeVec * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right hNLeT hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have hTPowNineBound := constant_le_pow_of_three_le hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← inv_pow_190_eq_mul_inv_pow_200 hTPos4]
    apply inv_lt_one_of_one_lt₀
    have := constant_le_pow_of_three_le hT (k := 190) (by norm_num)
    linarith

theorem combined_error_le_beta_inv_pow_190 {T β betaScale2 degreeVec : ℝ} (hT : 100 ≤ T) (hNPos7 : 0 ≤ degreeVec) (hNLeT : degreeVec ≤ T) (hβ : T ^ 200 ≤ β)
    (hActivityLe : betaScale2 ≤ β * T ^ 2) :
    41 * degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (betaScale2 * (41 * degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * betaScale2 / T ^ 200 + 4 +
      betaScale2 * (41 * degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos hTPos4 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have hInvMulTPowTwoHundred : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have hBetaNonneg2 : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : degreeVec * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right hNLeT hu.le
    nlinarith
  have he0 : 0 ≤ 41 * degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have hPowerLowerBound := constant_le_pow_of_three_le hT (k := 10) (by norm_num)
  have hCubeInvLeTenthInv : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [inv_pow_190_eq_mul_inv_pow_200 hTPos4, div_eq_mul_inv]
    have hA1 : betaScale2 * (41 * degreeVec * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul hActivityLe he he0 (by positivity)
    have hA2 : 2 * betaScale2 * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have hFourLeScaledBeta : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have hPolynomialLeTPowTen : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := constant_le_pow_of_three_le hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left hPolynomialLeTPowTen (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem tau_le_inv_pow_1000 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le hOneLeT5
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem scaled_ratio_le_three_inv_pow_939 {T k AlgNumbers tetrahedralNumber : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (hQPos9 : 0 < AlgNumbers) (hMulPowLe2 : AlgNumbers * T ^ c ≤ tetrahedralNumber) : (k + 2) * AlgNumbers / tetrahedralNumber ≤ 3 * (T ^ 939)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ hOneLeT5 hc
  have hNPos7 : 0 < tetrahedralNumber := lt_of_lt_of_le (by positivity) hMulPowLe2
  rw [div_le_iff₀ hNPos7]
  have hInvMulTPow939 : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : AlgNumbers * (T ^ 939 * T ^ 61) ≤ tetrahedralNumber := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' hQPos9.le) hMulPowLe2
  have hInvTPow939Nonneg : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' hInvTPow939Nonneg
  have e : (T ^ 939)⁻¹ * (AlgNumbers * (T ^ 939 * T ^ 61)) = AlgNumbers * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (AlgNumbers * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (AlgNumbers * T ^ 61) := by ring
      _ = AlgNumbers * T ^ 61 := by rw [hInvMulTPow939, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ hOneLeT5
    linarith
  have := mul_le_mul_of_nonneg_right h2 hQPos9.le
  nlinarith

theorem tau_half_add_error_le_inv_pow_804 {T τ w : ℝ} (hT : 100 ≤ T) (hTauLower : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := constant_le_pow_of_three_le hT (k := 135) (by norm_num)
    linarith
  linarith

theorem prime_ratio_le_inv_pow_1000 {T pairBound2 stepUpper G AlgNumbers tetrahedralNumber : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ pairBound2)
    (hStepLe11 : pairBound2 ≤ stepUpper) (hG : 1 ≤ G) (hScaledYBound : stepUpper * G ≤ AlgNumbers) (hMulPowLe2 : AlgNumbers * T ^ c ≤ tetrahedralNumber) : pairBound2 / tetrahedralNumber ≤ (T ^ 1000)⁻¹ := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have hUpperBoundNonneg : 0 ≤ stepUpper := le_trans hP0 hStepLe11
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ hOneLeT5 hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : pairBound2 * T ^ 1000 ≤ tetrahedralNumber := by
    have a1 : pairBound2 * T ^ 1000 ≤ stepUpper * T ^ c := mul_le_mul hStepLe11 hc' hS.le hUpperBoundNonneg
    have a2 : stepUpper ≤ AlgNumbers := le_trans (le_mul_of_one_le_right hUpperBoundNonneg hG) hScaledYBound
    have a3 : stepUpper * T ^ c ≤ AlgNumbers * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have hNPos7 : 0 < tetrahedralNumber := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ hNPos7, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem beta_mul_pow_mul_cube_le_lambda {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have hOneLeT5 : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hOneLeT5 (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem weighted_cost_le_beta_mul_T_pow {T β betaScale2 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hScaleNonneg6 : 0 ≤ betaScale2) (hActivityLe : betaScale2 ≤ β * T ^ 2) :
    betaScale2 * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right hActivityLe h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := constant_le_pow_of_three_le hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ hOneLeT5
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have hProductLeMulExtraPow : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans hProductLeMulExtraPow
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end ZeroEstimates

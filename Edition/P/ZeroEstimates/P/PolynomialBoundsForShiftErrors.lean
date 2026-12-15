/- Reading edition
Bounds logarithmic expressions and their weighted variants by powers of β, T, and R, then
specializes the estimates to R = T^cH.
-/

module
public import Mathlib

@[expose] public section

namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift

theorem log_term_nonneg_and_le {T β numTerms supportedSet R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ numTerms) (hNLeT : numTerms ≤ T)
    (hc0 : 0 ≤ supportedSet) (hCLeT3 : supportedSet ≤ T) (hR : 1 ≤ R) :
    0 ≤ numTerms * (β * R) + supportedSet * numTerms * (numTerms * (R + 2)) * Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹) ∧
    numTerms * (β * R) + supportedSet * numTerms * (numTerms * (R + 2)) * Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have hTPos4 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos hTPos4 200
  have hA : numTerms * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ numTerms * (R + 2) := by nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have hLogLe : Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set logTerm := Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹) with hHalfLeLog
  have hProdLeTSq : supportedSet * numTerms ≤ T * T := mul_le_mul hCLeT3 hNLeT (by linarith) hTPos4.le
  have hProdNonneg : 0 ≤ supportedSet * numTerms := mul_nonneg hc0 (by linarith)
  have hSizeProductLe : supportedSet * numTerms * (numTerms * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul hProdLeTSq hA (by linarith) (by positivity)
  have hSizeProductNonneg : 0 ≤ supportedSet * numTerms * (numTerms * (R + 2)) := mul_nonneg hProdNonneg (by linarith)
  have h2 : supportedSet * numTerms * (numTerms * (R + 2)) * logTerm ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul hSizeProductLe hLogLe hLogNonneg (by positivity)
  have hBigProdNonneg : 0 ≤ supportedSet * numTerms * (numTerms * (R + 2)) * logTerm := mul_nonneg hSizeProductNonneg hLogNonneg
  have h3 : numTerms * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right hNLeT (by positivity)
  have hCeilBetaRNonneg : 0 ≤ numTerms * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have hTLeTPow : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hRLeRSq : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul hTLeTPow hRLeRSq (by linarith) (by positivity)
  have hTPowRSqNonneg : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ hTPowRSqNonneg
    linarith
  have hTBetaREq : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem scaled_log_term_le {T β numTerms auxLen supportedSet R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ numTerms) (hNLeT : numTerms ≤ T)
    (hPowDvdPow : 0 ≤ auxLen) (hAuxLe2 : auxLen ≤ T) (hc0 : 0 ≤ supportedSet) (hCLeT3 : supportedSet ≤ T) (hR : 1 ≤ R) :
    auxLen * (8 * (numTerms * (R + 2)) * numTerms ^ 3 * (numTerms * (β * R) + supportedSet * numTerms * (numTerms * (R + 2)) *
      Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_term_nonneg_and_le hT hβ hN1 hNLeT hc0 hCLeT3 hR
  have hTPos4 : 0 < T := by linarith
  have hA : numTerms * (R + 2) ≤ 3 * T * R := by nlinarith
  have hCeilRAddNonneg : 0 ≤ numTerms * (R + 2) := by nlinarith
  have hCeilCubeLeTCube : numTerms ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) hNLeT 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := numTerms * (β * R) + supportedSet * numTerms * (numTerms * (R + 2)) * Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹) with hI3
  have h1 : 8 * (numTerms * (R + 2)) * numTerms ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) hCeilCubeLeTCube (by positivity) (by positivity)
  have hEightProdNonneg : 0 ≤ 8 * (numTerms * (R + 2)) * numTerms ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (numTerms * (R + 2)) * numTerms ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : auxLen * (8 * (numTerms * (R + 2)) * numTerms ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul hAuxLe2 h2 (mul_nonneg hEightProdNonneg hI0) hTPos4.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have hConstLeTPow : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hConstLeTPow (pow_pos hTPos4 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have hBetaTPowRCubeEq : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [hBetaTPowRCubeEq]
  exact this

theorem weighted_log_term_le {T β numTerms supportedSet betaScale2 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ numTerms) (hNLeT : numTerms ≤ T)
    (hc0 : 0 ≤ supportedSet) (hCLeT3 : supportedSet ≤ T) (hMatchNonneg2 : 0 ≤ betaScale2) (hMatchLe2 : betaScale2 ≤ β * T ^ 2) (hR : 1 ≤ R) :
    betaScale2 * (numTerms * (β * R) + supportedSet * numTerms * (numTerms * (R + 2)) *
      Real.log (2 * (numTerms * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_term_nonneg_and_le hT hβ hN1 hNLeT hc0 hCLeT3 hR
  have hTPos4 : 0 < T := by linarith
  have h1 := mul_le_mul hMatchLe2 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have hNineteenTPowLe : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos hTPos4 206).le
    linarith
  have hRSqLeRCube : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul hNineteenTPowLe hRSqLeRCube (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem scaled_log_term_le_lambda {T β numTerms auxLen supportedSet Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ numTerms) (hNLeT : numTerms ≤ T)
    (hPowDvdPow : 0 ≤ auxLen) (hAuxLe2 : auxLen ≤ T) (hc0 : 0 ≤ supportedSet) (hCLeT3 : supportedSet ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    auxLen * (8 * (numTerms * (T ^ cH + 2)) * numTerms ^ 3 * (numTerms * (β * T ^ cH) + supportedSet * numTerms * (numTerms * (T ^ cH + 2)) *
      Real.log (2 * (numTerms * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (scaled_log_term_le hT hβ hN1 hNLeT hPowDvdPow hAuxLe2 hc0 hCLeT3 hR).trans (le_trans ?_ hΛ)
  have hTPos4 : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem weighted_log_term_le_power {T β numTerms supportedSet betaScale2 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ numTerms) (hNLeT : numTerms ≤ T)
    (hc0 : 0 ≤ supportedSet) (hCLeT3 : supportedSet ≤ T) (hMatchNonneg2 : 0 ≤ betaScale2) (hMatchLe2 : betaScale2 ≤ β * T ^ 2) :
    betaScale2 * (numTerms * (β * T ^ cH) + supportedSet * numTerms * (numTerms * (T ^ cH + 2)) *
      Real.log (2 * (numTerms * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (weighted_log_term_le hT hβ hN1 hNLeT hc0 hCLeT3 hMatchNonneg2 hMatchLe2 hR).trans ?_
  have hTPos4 : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift

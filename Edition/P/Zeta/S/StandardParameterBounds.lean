/- Reading edition
Packages standard parameter hypotheses and proves nonnegativity, domination and scaling
lemmas for a monomial error quantity, giving quadratic upper and lower bounds and norm
bounds used in assembly arguments.
-/

module

public import Mathlib

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.StandardParameterBounds

def errorSum (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  hOneLeK3 : 1 ≤ k
  hOneLeSigma : 1 ≤ σ
  hSigmaLeS : σ ≤ s
  hOneLeM8 : 1 ≤ M
  hTwoLeTheta : 2 ≤ Θ
  hundred_le_T : 100 ≤ T
  hThetaSqLePhi : Θ ^ 2 ≤ Φ
  hLoPos5 : 0 < lo
  hLoLeHi5 : lo ≤ hi
  hFourHiLe3 : 4 * hi ≤ k * σ
  hVarpiNonneg : 0 ≤ ϖ
  hHundredLeK3 : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.error_sum_terms_nonneg (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.hOneLeK3]
  have hσ : 0 ≤ σ := by linarith [h.hOneLeSigma]
  have hhi : 0 ≤ hi := by linarith [h.hLoPos5, h.hLoLeHi5]
  have hM : 0 ≤ M := by linarith [h.hOneLeM8]
  have hs : 0 ≤ s := by linarith [h.hOneLeSigma, h.hSigmaLeS]
  have hT : 0 ≤ T := by linarith [h.hundred_le_T]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.hVarpiNonneg, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem monoElt_nonneg (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ errorSum k σ hi M T ϖ s := by
  obtain ⟨t1, t2, hEstimate13, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  unfold errorSum
  linarith

theorem Std.terms_le_monoElt (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ errorSum k σ hi M T ϖ s ∧ hi ^ 2 ≤ errorSum k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ errorSum k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ errorSum k σ hi M T ϖ s := by
  obtain ⟨t1, t2, hEstimate13, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  unfold errorSum
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.basic_bounds (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * errorSum k σ hi M T ϖ s := by
  have hk := h.hOneLeK3
  have hσ := h.hOneLeSigma
  have hM := h.hOneLeM8
  have hΘ := h.hTwoLeTheta
  have hThetaSqBound := h.hThetaSqLePhi
  have hhi : 0 < hi := lt_of_lt_of_le h.hLoPos5 h.hLoLeHi5
  have hs : 1 ≤ s := le_trans hσ h.hSigmaLeS
  have hKSq2 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.hundred_le_T]
  have hFourLePhi : 4 ≤ Φ := by nlinarith
  have hFourLePhiM : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, hFourLePhi,
    by nlinarith, hFourLePhiM, hs, by linarith [h.hFourHiLe3], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hKSq2) hs
  · exact mul_nonneg (by linarith) (monoElt_nonneg h)

theorem Std.le_scaled_monoElt (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ errorSum k σ hi M T ϖ s) :
    x ≤ Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, hFourLePhiM, -, -, -, -⟩ := h.basic_bounds
  exact hx.trans (le_mul_of_one_le_left (monoElt_nonneg h) (by linarith))

theorem Std.const_mul_scaled_le (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * errorSum k σ hi M T ϖ s) ≤ K * Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hLastNonneg⟩ := h.basic_bounds
  have := mul_le_mul_of_nonneg_right hc hLastNonneg
  linarith

theorem Std.mul_sq_sigma_le_mul_sq_scale (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, hFourLePhi, hThetaSqBound, -, -, -, -, -⟩ := h.basic_bounds
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.hSigmaLeS (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.hSigmaLeS])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.mul_le_mul_error_sum (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ errorSum k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, hFourLePhi, -, -, -, -, -, -⟩ := h.basic_bounds
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.small_term_le_and_nonneg (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, hScalarCondition, hInvTLeOne2, -, -, -, -, -, -, -⟩ := h.basic_bounds
  obtain ⟨-, -, -, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  have hTPos4 : 0 < T := by linarith [h.hundred_le_T]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left hInvTLeOne2 hMulNonneg6
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg hMulNonneg6 hScalarCondition.le

theorem sq_norm_bound_le_scaled (h : Std k σ lo hi M Θ T ϖ s Φ K) {S gradNorm nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (hMassNonneg : 0 ≤ gradNorm)
    (hSqLeSum : gradNorm ^ 2 ≤ S + T⁻¹) (hBaseAux3 : 0 ≤ nz) (hnz : nz ≤ σ * gradNorm + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, hScalarCondition, hInvTLeOne2, hFourLePhi, hThetaSqBound, hFourLePhiM, hs1, -, hScaleControl, hLastNonneg⟩ := h.basic_bounds
  obtain ⟨-, -, hMonoLe3, hKSqDivLe⟩ := h.terms_le_monoElt
  obtain ⟨-, -, hEstimate13, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  have hOneLeT : 1 ≤ T := by linarith [h.hundred_le_T]
  have hTPos4 : 0 < T := by linarith
  have hΘ := h.hTwoLeTheta
  have hMThetaLower : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have hSigmaDivSqLe : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ hOneLeT)
  have hMassLeMTheta : gradNorm ≤ M * Θ := by nlinarith [sq_nonneg (gradNorm - 1)]
  have hKSq2 : 0 ≤ k ^ 2 := sq_nonneg k
  have hNzSqLe : nz ^ 2 ≤ (σ * gradNorm + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ hBaseAux3 hnz 2
  have hKSqMulLe := mul_le_mul_of_nonneg_left hNzSqLe hKSq2
  have hKSqSigmaSqLe : k ^ 2 * σ ^ 2 * gradNorm ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left hSqLeSum (mul_nonneg hKSq2 (sq_nonneg σ))
  have hKSqSigmaLe : k ^ 2 * σ ^ 2 * T⁻¹ ≤ errorSum k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact hKSqDivLe
  have f1 : k ^ 2 * σ * gradNorm ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left hMassLeMTheta (mul_nonneg hKSq2 hσ.le)
  have hTermBound := h.mul_sq_sigma_le_mul_sq_scale hThetaSqBound
  have hScaledCostBound : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * errorSum k σ hi M T ϖ s := mul_le_mul_of_nonneg_left hMonoLe3 (by nlinarith)
  have f2 : k ^ 2 * σ * gradNorm * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.small_term_le_and_nonneg
  have hStepBound := h.mul_le_mul_error_sum hThetaSqBound x0 (x1.trans hKSqDivLe)
  have hKSqLe : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left hKSq2 hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have hKSqSigmaDivLe : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left hSigmaDivSqLe hKSq2
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.hSigmaLeS hKSq2
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have hKSqSigmaDivSqLe : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)) hMulNonneg6
      _ = _ := mul_one _
  have hKSqTermBound := h.le_scaled_monoElt (hKSqLe.trans hMonoLe3)
  have hLinearTermBound := h.le_scaled_monoElt (hKSqSigmaDivLe.trans hMonoLe3)
  have hQuadTermBound := h.le_scaled_monoElt (hKSqSigmaDivSqLe.trans hKSqDivLe)
  have hMainTermBound2 := h.le_scaled_monoElt hKSqSigmaLe
  have hScaled9 := h.const_mul_scaled_le (c := 16) (by linarith [h.hHundredLeK3])
  have ex : k ^ 2 * (σ * gradNorm + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * gradNorm ^ 2 + 4 * (k ^ 2 * σ * gradNorm) +
      2 * (k ^ 2 * σ * gradNorm * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at hKSqMulLe
  linarith

theorem quadratic_upper_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F phiFactor : ℝ} (hPhiFactorNonneg : 0 ≤ phiFactor) (hTheta14 : phiFactor ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + phiFactor * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, hFourLePhi, -, -, -, -, -, -⟩ := h.basic_bounds
  obtain ⟨t1, t2, hEstimate13, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  have hSumLeMono : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ errorSum k σ hi M T ϖ s := by unfold errorSum; linarith
  have h2 := h.mul_le_mul_error_sum hTheta14 (by linarith) hSumLeMono
  have h3 := h.const_mul_scaled_le (c := 1) (by linarith [h.hHundredLeK3])
  linarith

theorem quadratic_lower_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) (coeff8 : ℝ) (hCoeffNonneg8 : 0 ≤ coeff8) (hK : 16 * coeff8 + 3 ≤ K)
    {S gradNorm binaryEquiv pairing7 auxiliary_structure_of_components : ℝ} (hSqLeSum : gradNorm ^ 2 ≤ S + T⁻¹) (hPairing8 : 2 * (k * σ) * pairing7 - (k * σ) ^ 2 * gradNorm ^ 2 ≤ binaryEquiv ^ 2)
    (hip : k * σ * S + auxiliary_structure_of_components - (coeff8 * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ pairing7) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * auxiliary_structure_of_components - K * Φ * M * errorSum k σ hi M T ϖ s ≤ binaryEquiv ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, hScalarCondition, hInvTLeOne2, hFourLePhi, hThetaSqBound, hFourLePhiM, hs1, hFourHiLe2, hScaleControl, hLastNonneg⟩ := h.basic_bounds
  obtain ⟨hFirstLe, -, hMonoLe3, hKSqDivLe⟩ := h.terms_le_monoElt
  obtain ⟨t1, -, hEstimate13, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  have hBaseBound := h.hOneLeK3
  have hKSigmaNonneg : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hThetaSqLePhi2 : Θ ^ 2 ≤ Φ := h.hThetaSqLePhi
  have hPhiMNonneg : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.small_term_le_and_nonneg
  have hSigmaDivSqNonneg : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 hSigmaDivSqNonneg
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = coeff8 * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have hQLe : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have hCoefThetaSqNonneg : 0 ≤ coeff8 * Θ ^ 2 := mul_nonneg hCoeffNonneg8 (sq_nonneg Θ)
  have hCrossTermLe : 2 * (k * σ) * (coeff8 * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (coeff8 * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQLe hCoefThetaSqNonneg) (by linarith)
  have hExpandSumEq : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * coeff8 * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * coeff8 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (coeff8 * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have hCrossTermEq : 2 * (k * σ) * (coeff8 * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * coeff8 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * coeff8 * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have hKSqSigmaLe : k ^ 2 * σ ^ 2 * T⁻¹ ≤ errorSum k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact hKSqDivLe
  have a1 := mul_le_mul_of_nonneg_left (h.mul_le_mul_error_sum hThetaSqLePhi2 t1 hFirstLe) hCoeffNonneg8
  have a2 := mul_le_mul_of_nonneg_left
    ((h.mul_sq_sigma_le_mul_sq_scale hThetaSqLePhi2).trans (mul_le_mul_of_nonneg_left hMonoLe3 hPhiMNonneg)) hCoeffNonneg8
  have a3 := mul_le_mul_of_nonneg_left (h.mul_le_mul_error_sum hThetaSqLePhi2 x0 (x1.trans hKSqDivLe)) hCoeffNonneg8
  have hMainTermBound3 := h.le_scaled_monoElt hKSqSigmaLe
  have hScaled9 := h.const_mul_scaled_le (c := 16 * coeff8 + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * errorSum k σ hi M T ϖ s := by
    rw [hExpandSumEq]
    have := hCrossTermLe.trans_eq hCrossTermEq
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have hKSigmaSqLe : (k * σ) ^ 2 * gradNorm ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left hSqLeSum (sq_nonneg _)
  linarith

theorem mass_lower_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU mExtra massFactor errorTerm4 : ℝ} (hm : ms = mU + mExtra) (hm0 : 0 ≤ ms)
    (hMassNonneg2 : 0 ≤ massFactor) (hn : massFactor ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * massFactor) ≤ errorTerm4) :
    -(k * hi * (σ * mExtra + σ * mU)) - K * Φ * M * errorSum k σ hi M T ϖ s ≤ hi * errorTerm4 := by
  obtain ⟨hk, hσ, hhi, hM, hScalarCondition, hInvTLeOne2, hFourLePhi, hThetaSqBound, hFourLePhiM, hs1, hFourHiLe2, hScaleControl, hLastNonneg⟩ := h.basic_bounds
  obtain ⟨-, -, hMonoLe3, hKSqDivLe⟩ := h.terms_le_monoElt
  have hΘ := h.hTwoLeTheta
  have hMThetaLower : 1 ≤ M * Θ := by nlinarith
  have hnle : massFactor ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have hKSqSigmaLe : k ^ 2 * σ ^ 2 * T⁻¹ ≤ errorSum k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact hKSqDivLe
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left hFourHiLe2 (mul_nonneg (mul_nonneg hk.le hσ.le) hScalarCondition.le)
  have hMainTermBound := h.le_scaled_monoElt hKSqSigmaLe
  have hKHiLe : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left hFourHiLe2 hk.le
  have a2 : k * hi * massFactor ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul hKHiLe hnle hMassNonneg2 (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.mul_sq_sigma_le_mul_sq_scale hThetaSqBound).trans (mul_le_mul_of_nonneg_left hMonoLe3 (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * massFactor ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hKHiLe hu0) hnle hMassNonneg2
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.small_term_le_and_nonneg
  have hStepBound2 := h.mul_le_mul_error_sum hThetaSqBound x0 (x1.trans hKSqDivLe)
  have hScaled9 := h.const_mul_scaled_le (c := 4) (by linarith [h.hHundredLeK3])
  subst hm
  linarith

theorem sq_norm_le_scaled (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny width8 : ℝ} (hNyNonneg2 : 0 ≤ ny) (hny : ny ≤ hi * width8 + 2)
    (hWNonneg9 : 0 ≤ width8) (hSqLe17 : width8 ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, hScalarCondition, hInvTLeOne2, hFourLePhi, hThetaSqBound, hFourLePhiM, hs1, hFourHiLe2, hScaleControl, hLastNonneg⟩ := h.basic_bounds
  obtain ⟨-, hSecondLe, hMonoLe3, -⟩ := h.terms_le_monoElt
  have e1 : ny ^ 2 ≤ (hi * width8 + 2) ^ 2 := pow_le_pow_left₀ hNyNonneg2 hny 2
  have e2 : (hi * width8 + 2) ^ 2 ≤ 2 * (hi ^ 2 * width8 ^ 2) + 8 := by nlinarith [sq_nonneg (hi * width8 - 2)]
  have hHiSqMulLe : hi ^ 2 * width8 ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hSqLe17 (sq_nonneg hi)
  have hHiStepBound := h.mul_le_mul_error_sum hThetaSqBound (sq_nonneg hi) hSecondLe
  have hEightLe : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hFourLePhiM) (sub_nonneg.2 hScaleControl)]
  have hPhiMLeMono : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * errorSum k σ hi M T ϖ s := mul_le_mul_of_nonneg_left hMonoLe3 (by linarith)
  have hScaled9 := h.const_mul_scaled_le (c := 4) (by linarith [h.hHundredLeK3])
  linarith

theorem le_of_sq_le_sq_of_nonneg5 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem two_mul_le_scaled (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg binaryEquiv phiFactor : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (hGEq15 : -(M * Θ * hi) ≤ Dg) (hPhiFactorNonneg : 0 ≤ phiFactor) (hTheta14 : phiFactor ≤ Φ) (hBinNonneg2 : 0 ≤ binaryEquiv)
    (hPairing8 : binaryEquiv ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + phiFactor * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * binaryEquiv ≤ K * Φ * M * errorSum k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, hScalarCondition, hInvTLeOne2, hFourLePhi, hThetaSqBound, hFourLePhiM, hs1, hFourHiLe2, hScaleControl, hLastNonneg⟩ := h.basic_bounds
  obtain ⟨-, -, hMonoLe3, -⟩ := h.terms_le_monoElt
  obtain ⟨t1, t2, hEstimate13, hMulNonneg6⟩ := h.error_sum_terms_nonneg
  have hΘ := h.hTwoLeTheta
  have hKSigmaNonneg : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := monoElt_nonneg h
  have hB1 : 1 ≤ errorSum k σ hi M T ϖ s := hScaleControl.trans hMonoLe3
  have hSumLeMono : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ errorSum k σ hi M T ϖ s := by unfold errorSum; linarith
  have d3 := h.mul_le_mul_error_sum hTheta14 (by linarith) hSumLeMono
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp hGEq15) (by linarith)
  have hCrossHiLe : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.hFourHiLe3]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ errorSum k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.hSigmaLeS hk.le
    have a2 := mul_le_mul_of_nonneg_right h.hOneLeK3 (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have hKSigmaSqLeMonoSq : (k * σ) ^ 2 ≤ errorSum k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ hKSigmaNonneg e1 2
  have hKSigmaSqBound : (k * σ) ^ 2 * (M * Θ) ≤ errorSum k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul hKSigmaSqLeMonoSq (by have := mul_le_mul_of_nonneg_left hThetaSqBound (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hFourLePhiMMono : 4 ≤ Φ * M * errorSum k σ hi M T ϖ s := by
    have := mul_le_mul hFourLePhiM hB1 (by norm_num) (by linarith); linarith
  have hFourMulSqLe : 4 * (Φ * M * errorSum k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * errorSum k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right hFourLePhiM (mul_nonneg (by linarith) (sq_nonneg _))
  have hFourMulLeSq : 4 * (Φ * M * errorSum k σ hi M T ϖ s) ≤ (Φ * M * errorSum k σ hi M T ϖ s) * (Φ * M * errorSum k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right hFourLePhiMMono hLastNonneg
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.hHundredLeK3 h.hHundredLeK3 (by norm_num) (by linarith [h.hHundredLeK3]); linarith
  have hMulSqLe := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * errorSum k σ hi M T ϖ s))
  have hsq : (2 * binaryEquiv) ^ 2 ≤ (K * Φ * M * errorSum k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * errorSum k σ hi M T ϖ s := by
    have := h.const_mul_scaled_le (c := 0) (by linarith [h.hHundredLeK3]); linarith
  exact le_of_sq_le_sq_of_nonneg5 hW hsq

end ZetaTheory.IsAdmissibleZeta.StandardParameterBounds

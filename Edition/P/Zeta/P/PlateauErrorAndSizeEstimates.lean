/- Reading edition
Combines scale separation and smallness assumptions to control replicated family sizes,
accumulated approximation errors, and square root terms in the plateau construction.
-/

module
public import P.Zeta.P.PlateauScaleSeparationBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds

theorem prod_le_pow_forty {Θ P M n : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (hMNonneg14 : 0 ≤ M) (hM : M ≤ Θ) (hnNonneg : 0 ≤ n)
    (hn : n ≤ Θ) : P * 2 * (M * (1200 * n + 1)) ≤ Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : P * 2 * (M * (1200 * n + 1)) ≤ Θ * 2 * (Θ * (1201 * Θ)) := by
    gcongr; linarith
  have e2 : Θ * 2 * (Θ * (1201 * Θ)) ≤ Θ ^ 5 := by
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h3 : 0 ≤ Θ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  exact e1.trans (e2.trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem dist2 {C h M n D deltaScaled Θ : ℝ} (hΘ : 100 ≤ Θ) (hOneLeC12 : 1 ≤ C) (hCScaledLeN : C * 10 ^ 7 ≤ n) (hn : n ≤ Θ) (hMNonneg14 : 0 ≤ M)
    (hM : M ≤ Θ) (hh : 0 ≤ h) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ) (hDeltaScaledNonneg : 0 ≤ deltaScaled) (hDeltaLeTheta : deltaScaled ≤ Θ) :
    (1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (deltaScaled + 1) ≤ h * Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hnNonneg : 0 ≤ n := by nlinarith
  have e1 : (1200 * n + 1) * D ≤ (1201 * Θ) * (h * Θ) := mul_le_mul (by linarith) hD (by positivity) (by positivity)
  have e2 : C * h * (M * (1200 * n + 1)) * (1202 * n) * (deltaScaled + 1) ≤
      (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) := by
    have hC : C ≤ Θ / 10 ^ 7 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hCNonneg : 0 ≤ C := by linarith
    gcongr <;> linarith
  have hPolyBound13 : (1201 * Θ) * (h * Θ) + (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ h * Θ ^ 40 := by
    have : (1201 * Θ) * Θ + (Θ / 10 ^ 7) * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ Θ ^ 5 := by
      have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    have h5 : Θ ^ 5 ≤ Θ ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (this.trans h5) hh]
  linarith

theorem scaled_error_le_inv_sqrt {T Θ o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hThetaPowLe5 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (hONonneg : 0 ≤ o) (ho : o ≤ T ^ (-(3 / 5 : ℝ))) :
    Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g1 := theta_factor_mul_neg_rpow_le hT hΘ hThetaPowLe5 (a := 1 / 2) (b := 3 / 5) (by norm_num)
  have g2 := theta_factor_mul_neg_rpow_le hT hΘ hThetaPowLe5 (a := 1 / 2) (b := 9 / 10) (by norm_num)
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLe : Θ ^ 2 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have a0 := Real.rpow_nonneg hTPos4.le (-(3 / 5 : ℝ))
  have base_specialization := Real.rpow_nonneg hTPos4.le (-(9 / 10 : ℝ))
  have hPowNonneg : 0 ≤ Θ ^ 1000 := by positivity
  have e1 : Θ ^ 2 * o ≤ Θ ^ 1000 * T ^ (-(3 / 5 : ℝ)) := mul_le_mul hPowLe ho hONonneg hPowNonneg
  have e2 : 1 ≤ Θ ^ 1000 := one_le_pow₀ h1
  nlinarith [mul_le_mul_of_nonneg_right e2 base_specialization]

theorem sqrt_four_hundred_mul_le_one {n X P : ℝ} (hP : 1 ≤ P) (h : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) :
    Real.sqrt (400 * n * X) ≤ 1 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have := Real.sqrt_nonneg (n * X)
  nlinarith

theorem height_bound_of_offdiag {Θ M n P q : ℝ} (hΘ : 100 ≤ Θ) (hMNonneg14 : 0 ≤ M) (hM : M ≤ Θ) (hnNonneg : 0 ≤ n) (hn : n ≤ Θ) (hP0 : 0 ≤ P)
    (hP : P ≤ Θ) (hQNonneg2 : 0 ≤ q) (hq : q ≤ Θ) : M * (1200 * n + 1) * P * q * 10 ^ 100 ≤ Θ ^ 110 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : M * (1200 * n + 1) * P * q ≤ Θ * (1201 * Θ) * Θ * Θ := by gcongr; linarith
  have e2 : (10 : ℝ) ^ 104 ≤ Θ ^ 106 := by
    calc (10 : ℝ) ^ 104 = 100 ^ 52 := by norm_num
      _ ≤ Θ ^ 52 := by gcongr
      _ ≤ Θ ^ 106 := pow_le_pow_right₀ h1 (by norm_num)
  have hPolyBound13 : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 ≤ Θ ^ 110 := by
    have : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 = 1201 * 10 ^ 100 * Θ ^ 4 := by ring
    rw [this, show Θ ^ 110 = Θ ^ 106 * Θ ^ 4 by ring]
    have h4 : 0 ≤ Θ ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e2 h4]
  nlinarith

theorem scaled_mul_add_le_mul {P X h Θ t : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (hXLower2 : 0 ≤ X) (hX : X ≤ h * Θ ^ 40)
    (hh : 1 ≤ h) (ht : Θ ^ 41 * 10 ^ 200 ≤ t) : P * (X + h) * 10 ^ 150 ≤ h * t := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : X + h ≤ 2 * h * Θ ^ 40 := by nlinarith [one_le_pow₀ h1 (n := 40)]
  have e2 : P * (X + h) ≤ Θ * (2 * h * Θ ^ 40) := mul_le_mul hP e1 (by linarith) (by linarith)
  have hPolyBound13 : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 ≤ h * t := by
    have : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 = h * (Θ ^ 41 * (2 * 10 ^ 150)) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ Θ ^ 41 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show Θ ^ 41 * (2 * 10 ^ 150) ≤ t by nlinarith) (by linarith : (0:ℝ) ≤ h)]
  nlinarith

theorem mul_le_rpow_one_div_thousand {N X T : ℝ} (hOneLeT5 : 1 ≤ T) (hNPos7 : 0 ≤ N) (hN : N ≤ T ^ (1 / 2000 : ℝ)) (hXLower2 : 0 ≤ X)
    (hX : X ≤ T ^ (1 / 10 ^ 5 : ℝ)) : N * X ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) < T := by linarith
  have e : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hX' : X ≤ T ^ (1 / 2000 : ℝ) := hX.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
  rw [e]; exact mul_le_mul hN hX' hXLower2 (Real.rpow_nonneg h0.le _)

theorem replicated_cost_le_scaled_height {N X h T size2 : ℝ} (hOneLeT5 : 1 ≤ T) (hNPos7 : 0 ≤ N) (hN : N ≤ T) (hXLower2 : 0 ≤ X)
    (hX : X * T * 10 ^ 20 ≤ h * T ^ 2) (hSign6 : 0 ≤ size2) (hlg : T ^ 8 * size2 * 10 ^ 12 ≤ h * T ^ 2) :
    N * (X + T ^ 6 * size2) + T ^ 5 * size2 ≤ h * T ^ 2 / 10 ^ 10 := by
  have h5 : T ^ 5 ≤ T ^ 8 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have h7 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have e1 : N * X ≤ T * X := mul_le_mul_of_nonneg_right hN hXLower2
  have e2 : N * (T ^ 6 * size2) ≤ T ^ 7 * size2 := by
    have : N * (T ^ 6 * size2) ≤ T * (T ^ 6 * size2) := mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  have hPolyBound13 : T ^ 7 * size2 ≤ T ^ 8 * size2 := mul_le_mul_of_nonneg_right h7 hSign6
  have hMulLe : T ^ 5 * size2 ≤ T ^ 8 * size2 := mul_le_mul_of_nonneg_right h5 hSign6
  nlinarith

theorem sqrt_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem le_sqrt_of_mem_unit_interval {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ≤ Real.sqrt η := by
  rw [Real.le_sqrt h0 h0]; nlinarith

theorem norm2 {N L n ε o weightBound6 T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hps : Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ)) (htT : T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ T) (hN1 : 1 ≤ N)
    (hN : N ≤ T ^ (1 / 2000 : ℝ)) (hLNonneg5 : 0 ≤ L) (hL : L ≤ Θ ^ 4) (hnNonneg : 0 ≤ n) (hn : n + 1 ≤ Θ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2) (hONonneg : 0 ≤ o) (ho : o ≤ 1) (hWNonneg6 : 0 ≤ weightBound6) (hWLeTheta2 : weightBound6 ≤ Θ) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * weightBound6 ≤ T / 2 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h1
  have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h1
  have hLNBound : L * (n + 1) ≤ Θ ^ 5 := by
    rw [show Θ ^ 5 = Θ ^ 4 * Θ by ring]; exact mul_le_mul hL hn (by linarith) (by positivity)
  have hSqrtLe : Real.sqrt N ≤ 2 * N := by linarith [sqrt_le_self_add_one (by linarith : (0 : ℝ) ≤ N)]
  have hSqrtL : Real.sqrt L ≤ 2 * Θ ^ 4 := by linarith [sqrt_le_self_add_one hLNonneg5]
  have hSqrtLe8 : Real.sqrt (L * (n + 1)) ≤ 2 * Θ ^ 5 := by
    linarith [sqrt_le_self_add_one (by positivity : (0 : ℝ) ≤ L * (n + 1))]
  have hA : ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 ≤ 8 * Θ ^ 5 := by
    have : ε * Real.sqrt L ≤ 2 * (2 * Θ ^ 4) := mul_le_mul hε hSqrtL (Real.sqrt_nonneg _) (by norm_num)
    have : Θ ^ 4 ≤ Θ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have hSumNonneg : 0 ≤ ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 := by positivity
  have e1 : 10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * weightBound6 ≤
      10 * (2 * N) * (8 * Θ ^ 5) * Θ := by
    gcongr
  have e2 : 10 * (2 * N) * (8 * Θ ^ 5) * Θ ≤ N * T ^ (1 / 10 ^ 5 : ℝ) := by
    have : 160 * Θ ^ 6 ≤ Θ ^ 1000 * 10 ^ 100 := by
      have : Θ ^ 6 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
      nlinarith [one_le_pow₀ h1 (n := 6)]
    have : 10 * (2 * N) * (8 * Θ ^ 5) * Θ = N * (160 * Θ ^ 6) := by ring
    rw [this]; gcongr; linarith
  have hTNonneg : (0 : ℝ) ≤ T := le_trans zero_le_one hOneLeT5
  have hPolyBound13 := mul_le_rpow_one_div_thousand (N := N) (X := T ^ (1 / 10 ^ 5 : ℝ)) hOneLeT5 (le_trans zero_le_one hN1) hN (Real.rpow_nonneg hTNonneg _) le_rfl
  have hRpowNonneg : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTNonneg _
  calc _ ≤ _ := e1
    _ ≤ _ := e2
    _ ≤ T ^ (1 / 1000 : ℝ) := hPolyBound13
    _ ≤ T / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : T ^ (1 / 1000 : ℝ) * 2 ≤ T ^ (1 / 1000 : ℝ) * 10 ^ 100 := mul_le_mul_of_nonneg_left (by norm_num) hRpowNonneg
      exact this.trans htT

theorem combined_sqrt_error_le_two {n X P η r innerRadius : ℝ} (hP : 1 ≤ P) (hEtaNonneg6 : 0 ≤ η) (hEtaRel : η ≤ Real.sqrt (n * X))
    (hs : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) (hr0 : 0 ≤ r) (hr : r * 10 ^ 12 ≤ 1) (ho : innerRadius ≤ 1) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + innerRadius ≤ 2 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hTranslate3 : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left hEtaRel (by linarith)
  nlinarith

theorem combined_sqrt_error_le_mul {n X P η r innerRadius K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (hEtaNonneg6 : 0 ≤ η)
    (hEtaRel : η ≤ Real.sqrt (n * X)) (hr0 : 0 ≤ r) (hONonneg : 0 ≤ innerRadius) (hLeR : innerRadius ≤ r) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + innerRadius + 2 * innerRadius ≤ K * (P * Real.sqrt (n * X) + r) := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hs0 := Real.sqrt_nonneg (n * X)
  have hTranslate3 : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left hEtaRel (by linarith)
  have hPs : 0 ≤ P * Real.sqrt (n * X) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK (add_nonneg hPs hr0)]

theorem combined_delta_error_le_mul {P δ η innerRadius K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (hDeltaLower3 : 0 ≤ δ) (hEtaNonneg6 : 0 ≤ η) (hEtaLe : η ≤ 1)
    (hONonneg : 0 ≤ innerRadius) (ho : innerRadius ≤ Real.sqrt η) :
    800 * (P * 2 * (δ + 2 * Real.sqrt η + η)) + innerRadius + 2 * innerRadius ≤ K * P * (δ + Real.sqrt η) := by
  have hη := le_sqrt_of_mem_unit_interval hEtaNonneg6 hEtaLe
  have hs0 := Real.sqrt_nonneg η
  have hProdNonneg : 0 ≤ P * (δ + Real.sqrt η) := by positivity
  have : K * P * (δ + Real.sqrt η) = K * (P * (δ + Real.sqrt η)) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hK hProdNonneg, mul_le_mul_of_nonneg_left hη (by linarith : (0:ℝ) ≤ P)]

theorem small_error_le_eta {o Θ η : ℝ} (hη : 0 < η) (hInvEtaLeTheta2 : η⁻¹ ≤ Θ) (hONonneg : 0 ≤ o) (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ η := by
  have h1 : 1 ≤ Θ * η := by
    have := mul_le_mul_of_nonneg_right hInvEtaLeTheta2 hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 hONonneg]

theorem small_error_le_sqrt_div {o Θ n P : ℝ} (hΘ : 1 ≤ Θ) (hn : 1 ≤ n) (hP0 : 0 < P) (hP : P ≤ Θ) (hONonneg : 0 ≤ o)
    (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ Real.sqrt (n / P) := by
  rw [Real.le_sqrt hONonneg (by positivity)]
  have hOThetaLe : o * Θ ≤ 1 := by nlinarith
  have hOLeOne : o ≤ 1 := by nlinarith
  rw [le_div_iff₀ hP0]
  nlinarith [mul_le_mul_of_nonneg_left hP hONonneg]

theorem amplified_error_le_one {T Θ E : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hThetaPowLe5 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (hENonneg : 0 ≤ E) (hE : E ≤ T ^ (-(1 / 2 : ℝ))) : Θ ^ 40 * E + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹ ≤ 1 := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have g := theta_factor_mul_neg_rpow_le hT hΘ hThetaPowLe5 (a := 0) (b := 1 / 2) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have g2 := theta_factor_mul_neg_rpow_le hT hΘ hThetaPowLe5 (a := 0) (b := 9 / 10) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g2
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLe37 : Θ ^ 40 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have a0 := Real.rpow_nonneg hTPos4.le (-(1 / 2 : ℝ))
  have base_specialization := Real.rpow_nonneg hTPos4.le (-(9 / 10 : ℝ))
  have hTi : T⁻¹ ≤ 1 / 10 := by
    rw [inv_le_comm₀ hTPos4 (by norm_num)]
    have : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    norm_num; exact le_trans this hT
  have e1 : Θ ^ 40 * E ≤ Θ ^ 1000 * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hPowLe37 hE hENonneg (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hp a0, mul_le_mul_of_nonneg_right hp base_specialization]

theorem final_error_le_sqrt_mul_theta_pow {T Θ o N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hThetaPowLe5 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN1 : 1 ≤ N) (hONonneg : 0 ≤ o) :
    Real.sqrt N * (Θ ^ 40 * (Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹) + 1 / T +
      5 * T⁻¹ ≤ Real.sqrt N * Θ ^ 200 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := theta_factor_mul_neg_rpow_le hT hΘ hThetaPowLe5 (a := 9 / 10) (b := 1) (by norm_num)
  rw [Real.rpow_neg_one] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hs : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have hInvTSign2 : 0 ≤ T⁻¹ := inv_nonneg.mpr hTPos4.le
  have hTi : T⁻¹ * 10 ^ 100 ≤ T ^ (-(9 / 10 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hp hInvTSign2]
  have base_specialization := Real.rpow_nonneg hTPos4.le (-(9 / 10 : ℝ))
  have h42 : Θ ^ 42 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have hPowLe37 : 2 * Θ ^ 40 + 2 ≤ Θ ^ 200 := by
    have : Θ ^ 40 * 100 ≤ Θ ^ 41 := by rw [show Θ ^ 41 = Θ ^ 40 * Θ by ring]; gcongr
    have : Θ ^ 41 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [one_le_pow₀ h1 (n := 40)]
  rw [one_div]
  have hs0 : 0 ≤ Real.sqrt N := by linarith
  have hPowMul : Θ ^ 40 * (Θ ^ 2 * o) ≤ Θ ^ 200 * o := by
    rw [show Θ ^ 40 * (Θ ^ 2 * o) = Θ ^ 42 * o by ring]; exact mul_le_mul_of_nonneg_right h42 hONonneg
  have eA := mul_le_mul_of_nonneg_left hPowMul hs0
  nlinarith [mul_le_mul_of_nonneg_left hTi hs0, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPowLe37 base_specialization) hs0]

theorem sq_theta_pow_add_inv_le {Θ T N : ℝ} (hΘ : 100 ≤ Θ) (hOneLeT5 : 1 ≤ T) (hN : Θ ^ 1000 ≤ N) : ((Θ ^ 40) ^ 4 + T⁻¹) ^ 2 ≤ N := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT5
  have hInvTSign2 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  have hp : (1 : ℝ) ≤ Θ ^ 160 := one_le_pow₀ h1
  have e1 : (Θ ^ 40) ^ 4 + T⁻¹ ≤ 2 * Θ ^ 160 := by rw [← pow_mul]; linarith
  have e2 : (2 * Θ ^ 160) ^ 2 ≤ Θ ^ 1000 := by
    have : (2 * Θ ^ 160) ^ 2 = 4 * Θ ^ 320 := by ring
    rw [this, show Θ ^ 1000 = Θ ^ 320 * Θ ^ 680 by ring]
    have : (4 : ℝ) ≤ Θ ^ 680 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    nlinarith [one_le_pow₀ h1 (n := 320)]
  calc _ ≤ (2 * Θ ^ 160) ^ 2 := by gcongr
    _ ≤ N := e2.trans hN

end ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds

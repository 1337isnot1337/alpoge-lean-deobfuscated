/- Reading edition
Proves root, logarithm and negative-power bounds for Theta and T. Bounds one
entropy term by h * T / 4. Bounds one error sum by an explicit multiple of h.
Bounds kappa * (n + 1) times a logarithm by S, given Theta ^ 6 at most S.
Name warnings: tetrahedralNumber, localConst, count5, base14 and constC3 are
arbitrary parameters. Their names do not give them those meanings. hLogFormLe
states that 1 is at most tetrahedralNumber, with no logarithm and no form.
hExpand11 has two meanings, and only one is an expansion.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.DimensionReduction2.ScaleArith

theorem theta_pow_le_T_root {Θ T : ℝ} {c k p : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hk : 0 < k) (hp : k * p ≤ c) :
    Θ ^ p ≤ T ^ ((k : ℝ)⁻¹) := by
  have h0 : 0 ≤ Θ ^ p := pow_nonneg (by linarith) _
  have h1 : (Θ ^ p) ^ k ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by rw [Nat.mul_comm]; exact hp)).trans hT
  calc Θ ^ p = ((Θ ^ p) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by omega)).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 _) h1 (by positivity)

theorem log_T_le_root {T : ℝ} (hT : 0 < T) (hs : (100 : ℝ) ^ 10 ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹)) :
    30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
  have hsq : T ^ (1 / 1000 : ℝ) = (T ^ (((2000 : ℕ) : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hl : Real.log T ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) / ((2000 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div hT.le (by norm_num)
  have hs0 : (0 : ℝ) ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hT.le _
  rw [hsq]
  generalize T ^ (((2000 : ℕ) : ℝ)⁻¹) = s at hl hs0 hs
  rw [div_inv_eq_mul] at hl
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hs hs0]

theorem T_neg_pow_le_theta_neg {T Θ A : ℝ} (hT : 0 < T) (hΘ : 100 ≤ Θ)
    (hp : Θ ^ (⌈A⌉₊ + 1) ≤ T ^ (((19683 : ℕ) : ℝ)⁻¹)) : T ^ (-((1 / 3 : ℝ) ^ 9)) ≤ Θ ^ (-A) / 100 := by
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hA : Θ ^ (A + 1) ≤ Θ ^ (⌈A⌉₊ + 1) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hOneLeTheta; push_cast; linarith [Nat.le_ceil A]
  have e1 : T ^ (((19683 : ℕ) : ℝ)⁻¹) = T ^ ((1 / 3 : ℝ) ^ 9) := by norm_num
  have e2 : (Θ ^ (A + 1))⁻¹ ≤ Θ ^ (-A) / 100 := by
    rw [Real.rpow_add hThetaPos, Real.rpow_one, Real.rpow_neg hThetaPos.le, mul_inv]
    have hpa : (0 : ℝ) < (Θ ^ A)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hThetaPos _)
    have hti : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hThetaPos (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hti hpa.le
    linarith
  rw [Real.rpow_neg hT.le]
  refine le_trans ?_ e2
  exact inv_anti₀ (Real.rpow_pos_of_pos hThetaPos _) (by rw [← e1]; exact hA.trans hp)

theorem count_mul_theta_le {count5 : ℕ} {Θ A : ℝ} (hΘ : 100 ≤ Θ) (hLeTheta3 : (count5 : ℝ) ≤ Θ) :
    (count5 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := by
  have hThetaPos : 0 < Θ := by linarith
  have e : Θ ^ (-(A + 2)) = Θ ^ (-A) / Θ ^ 2 := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub hThetaPos, Real.rpow_two]
  rw [e]
  have hpos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hThetaPos _
  have hCountHundredLeThetaSq : (count5 : ℝ) * 100 ≤ Θ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) count5]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hCountHundredLeThetaSq hpos.le]

theorem entropy_term_bounds2 {localConst n κ tetrahedralNumber : ℕ} {ϖ h Θ T : ℝ} (hΘ : 100 ≤ Θ) (hCLeTheta : (localConst : ℝ) ≤ Θ) (hNLeTheta4 : (n : ℝ) ≤ Θ)
    (hKappaLe3 : (κ : ℝ) ≤ Θ) (hKappaN : 1 ≤ (κ : ℝ) * n) (hLogFormLe : 1 ≤ (tetrahedralNumber : ℝ)) (hLogLe42 : Real.log tetrahedralNumber ≤ Θ)
    (hVarpiNonneg4 : 0 ≤ ϖ) (hϖ : ϖ ≤ h) (hT : Θ ^ 10 ≤ T) :
    0 ≤ (localConst : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n))) ∧
      (localConst : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n))) ≤ h * T / 4 := by
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hLogKappaN : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hKappaN
  have hLogNatNonneg : 0 ≤ Real.log (tetrahedralNumber : ℝ) := Real.log_nonneg hLogFormLe
  have hLogKNLe : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < κ * n by linarith)
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul hKappaLe3 hNLeTheta4 (by positivity) (by linarith)
    nlinarith
  have hLogSumNonneg : 0 ≤ Real.log (tetrahedralNumber : ℝ) + (localConst : ℝ) * n + localConst * Real.log ((κ : ℝ) * n) :=
    add_nonneg (add_nonneg hLogNatNonneg (by positivity)) (mul_nonneg (Nat.cast_nonneg _) hLogKappaN)
  have hL : Real.log (tetrahedralNumber : ℝ) + (localConst : ℝ) * n + localConst * Real.log ((κ : ℝ) * n) ≤ 3 * Θ ^ 3 := by
    have a1 : (localConst : ℝ) * n ≤ Θ * Θ := mul_le_mul hCLeTheta hNLeTheta4 (by positivity) (by linarith)
    have a2 : (localConst : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul hCLeTheta hLogKNLe hLogKappaN (by linarith)
    have hPowLe42 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
    have hPowMono12 : Θ ≤ Θ ^ 2 := by nlinarith
    nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) hLogSumNonneg), ?_⟩
  have hn2 : (n : ℝ) + 1 ≤ 2 * Θ := by linarith
  have e1 : (localConst : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n)))
      ≤ Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) := by
    have hThetaPos : 0 ≤ Θ := by linarith
    have hHNonneg : 0 ≤ h := le_trans hVarpiNonneg4 hϖ
    gcongr
  have hTwentyFourLe : (24 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have e2 : 24 * Θ ^ 8 ≤ T := by
    have hThetaPowTen : Θ ^ 2 * Θ ^ 8 = Θ ^ 10 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hTwentyFourLe (show (0 : ℝ) ≤ Θ ^ 8 by positivity)]
  have hExpand11 : Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) = h * (6 * Θ ^ 8) := by ring
  have hHTwentyFourThetaPowEightLeHT := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem error_sum_le2 {localConst n κ tetrahedralNumber : ℕ} {ϖ h constC3 t₁ t₂ t₃ t₄ : ℝ} (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ))
    (hLogFormLe : 1 ≤ (tetrahedralNumber : ℝ)) (hh : 1 ≤ h) (hϖ : ϖ ≤ h)
    (h₁ : 0 ≤ t₁) (h₁' : t₁ * 100 ≤ h) (h₂ : 0 ≤ t₂) (h₂' : t₂ * 100 ≤ h) (h₃ : 0 ≤ t₃)
    (h₃' : t₃ * 100 ≤ h) (h₄ : 0 ≤ t₄) (hTFourLe : t₄ * 100 ≤ h) (hConstGe : (localConst : ℝ) * (localConst + 1) + 1 ≤ constC3) :
    5 * ((5 * (n : ℝ))⁻¹ * ((localConst : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n))) + t₁)
        + t₂) + t₃ + t₄
      ≤ constC3 * h * (κ * (n + 1)) * n * (Real.log tetrahedralNumber + n + Real.log (κ * n)) := by
  have hNNeZero : (n : ℝ) ≠ 0 := by linarith
  have hKappaN : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have hLogKappaN : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hKappaN
  have hLogNatNonneg : 0 ≤ Real.log (tetrahedralNumber : ℝ) := Real.log_nonneg hLogFormLe
  have hB1 : 1 ≤ Real.log (tetrahedralNumber : ℝ) + n + Real.log ((κ : ℝ) * n) := by linarith
  have hOneLeKN : (1 : ℝ) ≤ κ * (n + 1) := one_le_mul_of_one_le_of_one_le hκ (by linarith)
  have hOneLeProduct : (1 : ℝ) ≤ κ * (n + 1) * n * (Real.log tetrahedralNumber + n + Real.log (κ * n)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeKN hn) hB1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * (κ * (n + 1)) * n * (Real.log tetrahedralNumber + n + Real.log (κ * n)) := ⟨_, rfl⟩
  have hHLeP : h ≤ P := by
    have := mul_le_mul_of_nonneg_left hOneLeProduct (show (0 : ℝ) ≤ h by linarith)
    rw [hP]; linarith
  have hLogSumBound : Real.log (tetrahedralNumber : ℝ) + localConst * n + localConst * Real.log ((κ : ℝ) * n)
      ≤ (localConst + 1) * (Real.log tetrahedralNumber + n + Real.log (κ * n)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) localConst) hLogNatNonneg]
  have e1 : 5 * ((5 * (n : ℝ))⁻¹ * ((localConst : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n)))
        + t₁) + t₂) + t₃ + t₄
      = (localConst : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n)))
        + ((n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄) := by
    field_simp
    ring
  rw [e1]
  have e2 : (localConst : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n)))
      ≤ localConst * (localConst + 1) * P := by
    have hLogSumNonneg : 0 ≤ Real.log (tetrahedralNumber : ℝ) + (localConst : ℝ) * n + localConst * Real.log ((κ : ℝ) * n) :=
      add_nonneg (add_nonneg hLogNatNonneg (by positivity)) (mul_nonneg (Nat.cast_nonneg _) hLogKappaN)
    calc _ ≤ (localConst : ℝ) * h * n * (κ * (n + 1) * ((localConst + 1) * (Real.log tetrahedralNumber + n + Real.log (κ * n)))) := by
          gcongr
      _ = _ := by rw [hP]; ring
  have hInvNLeOne : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hExpand11 : (n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄ ≤ P := by
    have := mul_le_of_le_one_left h₁ hInvNLeOne
    linarith
  have hP0 : 0 ≤ P := by linarith
  calc _ ≤ localConst * (localConst + 1) * P + P := add_le_add e2 hExpand11
    _ = ((localConst : ℝ) * (localConst + 1) + 1) * P := by ring
    _ ≤ constC3 * P := mul_le_mul_of_nonneg_right hConstGe hP0
    _ = _ := by rw [hP]; ring

theorem log_card_box_le2 {base14 n κ tetrahedralNumber : ℕ} {Θ S : ℝ} (hΘ : 100 ≤ Θ) (hC : (base14 : ℝ) + 1 ≤ Θ) (hNLeTheta4 : (n : ℝ) ≤ Θ)
    (hKappaLe3 : (κ : ℝ) ≤ Θ) (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ)) (hLogFormLe : 1 ≤ (tetrahedralNumber : ℝ)) (hLogLe42 : Real.log tetrahedralNumber ≤ Θ)
    (hS : Θ ^ 6 ≤ S) :
    (κ * (n + 1) : ℝ) * Real.log (2 * ((tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14) + 1) ≤ S := by
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hKappaN : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have hBasePos2 : (0 : ℝ) < tetrahedralNumber := by linarith
  have hBaseSuccPos : (0 : ℝ) < (base14 : ℝ) + 1 := by positivity
  have hKNPos : (0 : ℝ) < (κ : ℝ) * n := by linarith
  have hB' : (tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14 ≤ (tetrahedralNumber : ℝ) * ((base14 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ base14 := by
    gcongr; linarith
  have hOneLeSuccProduct : 1 ≤ (tetrahedralNumber : ℝ) * ((base14 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ base14 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLogFormLe (one_le_pow₀ (by linarith)))
      (one_le_pow₀ hKappaN)
  have hB0 : 0 ≤ (tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14 := by positivity
  have hLogTwoBound : Real.log (2 * ((tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14) + 1)
      ≤ Real.log (3 * ((tetrahedralNumber : ℝ) * ((base14 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ base14)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogThreeBound : Real.log (3 * ((tetrahedralNumber : ℝ) * ((base14 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ base14))
      = Real.log 3 + Real.log tetrahedralNumber + n * Real.log ((base14 : ℝ) + 1) + base14 * Real.log ((κ : ℝ) * n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hBasePos2.ne' (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [hLogThreeBound] at hLogTwoBound
  have hLogThreeLe : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogBaseSuccLeTheta : Real.log ((base14 : ℝ) + 1) ≤ Θ := by
    have := Real.log_le_sub_one_of_pos hBaseSuccPos; linarith
  have hLogKappaNLe : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos hKNPos
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul hKappaLe3 hNLeTheta4 (by positivity) (by linarith)
    nlinarith
  have hLogKappaN2 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hKappaN
  have a1 : (n : ℝ) * Real.log ((base14 : ℝ) + 1) ≤ Θ * Θ :=
    mul_le_mul hNLeTheta4 hLogBaseSuccLeTheta (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : (base14 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul (by linarith) hLogKappaNLe hLogKappaN2 (by linarith)
  have hPowLe42 : Θ ≤ Θ ^ 2 := by nlinarith
  have hPowMono12 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hsum : Real.log (2 * ((tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14) + 1) ≤ 4 * Θ ^ 3 := by nlinarith
  have hd : (κ * (n + 1) : ℝ) ≤ 2 * Θ ^ 2 := by nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * ((tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14) + 1) := Real.log_nonneg (by linarith)
  have hThetaPowFiveMulEightLe := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Θ by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 5)
  calc (κ * (n + 1) : ℝ) * Real.log (2 * ((tetrahedralNumber : ℝ) * (base14 : ℝ) ^ n * ((κ : ℝ) * n) ^ base14) + 1)
      ≤ (2 * Θ ^ 2) * (4 * Θ ^ 3) := mul_le_mul hd hsum hLogNonneg (by positivity)
    _ ≤ Θ ^ 6 := by nlinarith
    _ ≤ S := hS

end ZetaTheory.Base.DimensionReduction2.ScaleArith

/- Reading edition
Establishes three elementary real inequalities for a large scaling parameter S ≥ 100
bounding logarithmic complexity products, sums of scale powers, and weighted inverse
powers of S.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ScalePowerBounds

theorem log_factor_bound_le_scale_pow {S degreeVec T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ degreeVec) (hNLeT : degreeVec ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (hLNonneg5 : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * degreeVec * S ^ k + 2)) * Real.log (2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      degreeVec * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hOneLeSPowK : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have hOneLeSTen : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * degreeVec * S ^ k + 2) ≤ 8 * degreeVec * S ^ (k + 7) := by
    have h1 : 2 * degreeVec * S ^ k + 2 ≤ 4 * degreeVec * S ^ k := by nlinarith
    calc L * (2 * degreeVec * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * degreeVec * S ^ k) := by gcongr
      _ = 8 * degreeVec * S ^ (k + 7) := by ring
  have hOneLeL : 1 ≤ L * (2 * degreeVec * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * degreeVec * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ degreeVec) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le hLNonneg5 h2
  have hx : 2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * degreeVec * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * degreeVec * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * degreeVec * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * degreeVec * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have hLogLe : Real.log (2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * degreeVec * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have hLogExpand : Real.log (16 * degreeVec * S ^ (k + 17)) = Real.log 16 + Real.log degreeVec + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hLogSixteenLeS : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have hLogCeilLe : Real.log degreeVec ≤ S := (Real.log_le_log (by linarith) hNLeT).trans (hT.trans hz)
  have hLogSLeS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLogLeLinear : Real.log (2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left hLogSLeS (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hSCubeLarge : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * degreeVec * S ^ k + 2)) * Real.log (2 * (L * (2 * degreeVec * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * degreeVec * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact hLogLeLinear.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (degreeVec * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (degreeVec * S ^ (2 * k + 27)) := by gcongr
    _ = degreeVec * S ^ (2 * k + 30) := by ring

theorem sum_scale_powers_le_combined {S M degreeVec β : ℝ} (ceG scaleExponent2 : ℕ) (hHundredLeS : 100 ≤ S) (hNPos7 : 0 ≤ degreeVec) (hNM : degreeVec ≤ M)
    (hOneLeBeta3 : 1 ≤ β) :
    2 * M * β * S ^ ceG + 2 * degreeVec * β * S ^ scaleExponent2 + degreeVec * S ^ (2 * scaleExponent2 + 30) ≤
      2 * M * β * S ^ (ceG + 2 * scaleExponent2 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hPowMono : ∀ m, m + 1 ≤ ceG + 2 * scaleExponent2 + 33 → S ^ m * 100 ≤ S ^ (ceG + 2 * scaleExponent2 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left hHundredLeS (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (ceG + 2 * scaleExponent2 + 33) := pow_le_pow_right₀ hS1 hm
  have hBetaPos : 0 < β := by linarith
  have hMNonneg : 0 ≤ M := hNPos7.trans hNM
  have hMBetaNonneg : 0 ≤ M * β := mul_nonneg hMNonneg hBetaPos.le
  have hCeilBetaNonneg : 0 ≤ degreeVec * β := mul_nonneg hNPos7 hBetaPos.le
  have hP0 : 0 ≤ S ^ (ceG + 2 * scaleExponent2 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (hPowMono ceG (by omega)) hMBetaNonneg
  have p2 := mul_le_mul_of_nonneg_left (hPowMono scaleExponent2 (by omega)) hCeilBetaNonneg
  have hMulCeil := mul_le_mul_of_nonneg_left (hPowMono (2 * scaleExponent2 + 30) (by omega)) hNPos7
  have hMulNM := mul_le_mul_of_nonneg_right hNM (mul_nonneg hBetaPos.le hP0)
  have hSizeLeMBeta : degreeVec ≤ M * β := hNM.trans (le_mul_of_one_le_right hMNonneg hOneLeBeta3)
  have hMulP := mul_le_mul_of_nonneg_right hSizeLeMBeta hP0
  have hMulNonneg := mul_nonneg hMBetaNonneg hP0
  linarith

theorem inverse_scale_sum_le_inv_cube {Λ M β S : ℝ} (hHundredLeS : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have hDivPowBound : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left hHundredLeS (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [hDivPowBound 4 le_rfl, hDivPowBound 5 (by norm_num), hDivPowBound 8 (by norm_num)]

end ZetaTheory.ScalePowerBounds

end

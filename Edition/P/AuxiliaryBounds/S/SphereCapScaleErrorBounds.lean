/- Reading edition
Derives logarithmic growth bounds and controls a scaled quotient error simultaneously by a
quarter of the tolerance and an inverse power of the cardinality bound.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ScaleErrorEstimates
open ZeroEstimates

theorem error_le_twice_inv_pow {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (hTauNonneg : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    hKBound6 τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have hOneLeT22 : (1 : ℝ) ≤ T := by linarith
  have hTPos : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hTauNonneg hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos hTPos 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos hTPos 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos hTPos 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos hTPos 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ hOneLeT22 (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos hTPos 375).le
    positivity
  unfold hKBound6
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem log_one_add_le_sq2 {cardBound T β P u : ℝ} (hCardBoundGe : 100 ≤ cardBound) (hT : T = cardBound ^ 30) (hβ : 1 ≤ β)
    (hLogBetaLe : Real.log β ≤ T) (hP : 1 ≤ P) (hPLeCardBound : P ≤ cardBound) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have hOneLeT22 : (1 : ℝ) ≤ cardBound := by linarith
  have hCardBoundPos : 0 < cardBound := by linarith
  have hBetaPos5 : 0 < β := by linarith
  have hCardBoundLeT2 : cardBound ≤ T := by rw [hT]; exact le_self_pow₀ hOneLeT22 (by norm_num)
  have hTPos4 : 0 < T := by linarith
  have hTSq2 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ cardBound * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeT22 hβ) hTSq2
  have hu' : u ≤ 8 * (cardBound * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * cardBound * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hBetaPos5.le) (sq_nonneg T)
      _ = 8 * (cardBound * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * cardBound * β * T ^ 2 := by linarith
  have hLogOneAddULe : Real.log (1 + u) ≤ Real.log (16 * cardBound * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * cardBound * β * T ^ 2) = Real.log (16 * cardBound) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) hCardBoundPos) hBetaPos5).ne' (pow_pos hTPos4 2).ne',
      Real.log_mul (mul_pos (by norm_num) hCardBoundPos).ne' hBetaPos5.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * cardBound) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * cardBound by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hTPos4
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem log_eight_mul_scale_sq_bounds {cardBound T β : ℝ} (hCardBoundGe : 100 ≤ cardBound) (hT : T = cardBound ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * cardBound ^ 61) := by
  have hOneLeT22 : (1 : ℝ) ≤ cardBound := by linarith
  have hTSq2 : T ^ 2 = cardBound ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * cardBound ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ hOneLeT22)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [hTSq2]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ cardBound by linarith) (le_trans zero_le_one hY)
  rw [hTSq2]
  linarith

theorem scaled_quotient_error_bounds {cardBound T β τ d P u Γ q q' : ℝ} {c : ℕ} (hCardBoundGe : 100 ≤ cardBound) (hT : T = cardBound ^ 30) (hc : 1000 ≤ c)
    (hTPowLeBeta : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (hPowDvdPow : 0 ≤ d) (hd : d ≤ cardBound) (hP : 1 ≤ P) (hPLeCardBound : P ≤ cardBound) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * cardBound) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (cardBound ^ 1000)⁻¹ := by
  have hOneLeT22 : (1 : ℝ) ≤ cardBound := by linarith
  have hCardBoundPos : 0 < cardBound := by linarith
  have hCardBoundLeT : cardBound ≤ T := by rw [hT]; exact le_self_pow₀ hOneLeT22 (by norm_num)
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : 0 < T := by linarith
  have hTPowLeBeta2 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ hOneLeT hc) hTPowLeBeta
  have hOneLeBeta : 1 ≤ β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta2
  have hBetaPos5 : 0 < β := by linarith
  have hGammaPos : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos hBetaPos5 hCardBoundPos) 3) hΓ
  have hu' : u ≤ 8 * cardBound * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hBetaPos5.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ hGammaPos (pow_pos hBetaPos5 2)]
    calc d * u * β ^ 2 ≤ cardBound * (8 * cardBound * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 hCardBoundPos.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * cardBound ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * cardBound ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT22 (by norm_num)) (pow_pos hBetaPos5 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * cardBound) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have hQPrimeGammaPos : 0 < q' * Γ := mul_pos h hGammaPos
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hPowDvdPow hu0) hq') hQPrimeGammaPos hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ hOneLeT (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := hTPowLeBeta2
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos hBetaPos5 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 hBetaPos5.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have hScaledTSqLeTPow : 8 * T ^ 2 * cardBound ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = cardBound ^ 1000 * cardBound ^ 20 := by rw [hT]; ring
    have b : 8 ≤ cardBound ^ 20 := le_trans (by linarith) (le_self_pow₀ hOneLeT22 (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos hCardBoundPos 1000).le
    have hScaledCardPowLeTPow : 8 * cardBound ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * cardBound ^ 1000 = T ^ 2 * (8 * cardBound ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left hScaledCardPowLeTPow (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (cardBound ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos hBetaPos5 2) (pow_pos hCardBoundPos 1000)]
    have := le_self_pow₀ hOneLeBeta (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.ScaleErrorEstimates

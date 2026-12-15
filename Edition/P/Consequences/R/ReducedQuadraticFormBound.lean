/- Reading edition
Uses positivity of the integer form a² − |ab| + b² to bound |m + nτ| from below by 1 and
above in terms of the reduced period ratio and coefficient sizes.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

namespace ReducedQuadFormBound

open Complex

private lemma quad_form_pos_int (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
  have h0 : 0 < a ^ 2 - |a * b| + b ^ 2 := by
    rw [abs_mul]
    rcases h with h | h
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg b, sq_abs a, sq_abs b]
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg a, sq_abs a, sq_abs b]
  omega

theorem reduced_quad_form_bound_holds : ReducedQuadFormBound := by
  intro Λ l M originData ν₁ hReductionBound hl hτ h0 h1 hν
  obtain ⟨hle, hTailBound⟩ := hReductionBound
  set τ := Λ.ω₂ / Λ.ω₁ with hTauDef2
  have hω : Λ.ω₁ ≠ 0 := by
    intro h
    have := Λ.indep.ne_zero 0
    simp [h] at this
  have hτ1 : 1 ≤ ‖τ‖ := by
    rw [hTauDef2, norm_div, le_div_iff₀ (norm_pos_iff.mpr hω)]
    simpa using hle
  set x := τ.re
  set y := τ.im
  have hnorm : ‖τ‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hx : |x| ≤ 1 / 2 := hTailBound
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    have : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    nlinarith
  have general_type_specialization_of_inputs : |y| ≤ l := le_trans (Complex.abs_im_le_norm τ) hτ
  have hWitness : ‖(originData : ℂ) + ν₁ * τ‖ ^ 2 = (originData + ν₁ * x) ^ 2 + (ν₁ * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add]
    ring
  have hEvalEq6 := quad_form_pos_int originData ν₁ hν
  have hValLe2 : (1 : ℝ) ≤ (originData : ℝ) ^ 2 - |(originData : ℝ) * ν₁| + (ν₁ : ℝ) ^ 2 := by exact_mod_cast hEvalEq6
  have hIdem : -|(originData : ℝ) * ν₁| ≤ 2 * (originData * ν₁ * x) := by
    have : |2 * ((originData : ℝ) * ν₁ * x)| ≤ |(originData : ℝ) * ν₁| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg ((originData : ℝ) * ν₁)]
    linarith [neg_abs_le (2 * ((originData : ℝ) * ν₁ * x))]
  have hxy : 1 ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hsq : 1 ≤ ‖(originData : ℂ) + ν₁ * τ‖ ^ 2 := by
    rw [hWitness]
    nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg (ν₁ : ℝ))]
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [norm_nonneg ((originData : ℂ) + ν₁ * τ)]
  · rw [hWitness]
    have hMBound : |(originData : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h0
    have hM1 : |(ν₁ : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    have hA : |(originData : ℝ) + ν₁ * x| ≤ 3 / 2 * M := by
      calc |(originData : ℝ) + ν₁ * x| ≤ |(originData : ℝ)| + |(ν₁ : ℝ)| * |x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + M * (1 / 2) := by gcongr
        _ = 3 / 2 * M := by ring
    have hA2 : ((originData : ℝ) + ν₁ * x) ^ 2 ≤ 9 / 4 * (M : ℝ) ^ 2 := by
      have := sq_abs ((originData : ℝ) + ν₁ * x)
      nlinarith [abs_nonneg ((originData : ℝ) + ν₁ * x)]
    have hTwoLe : ((ν₁ : ℝ) * y) ^ 2 ≤ (M : ℝ) ^ 2 * y ^ 2 := by
      rw [mul_pow]
      have : (ν₁ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM1 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
    have hYY : y ^ 2 ≤ l * |y| := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hYY hM2, mul_le_mul_of_nonneg_left hy2 hM2]

end ReducedQuadFormBound

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

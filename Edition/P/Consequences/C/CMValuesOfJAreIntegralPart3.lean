/- Reading edition
If a scaled lattice admits a non-integer complex multiplier, then the modular j-value at τ
is an algebraic integer.
-/

module
public import P.Consequences.N.NonsquareValueOfDefiniteQuadratic
public import P.Consequences.H.HeckeRepresentativesAndModularPolynomialsPart3
public import P.Consequences.S.ScaledStandardPeriodPairPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

theorem j_integral_of_nontrivial_multiplier {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (h : ∀ ω ∈ (scaledPeriodPair4 τ μ hμ).lattice, α * ω ∈ (scaledPeriodPair4 τ μ hμ).lattice) :
    IsIntegral ℤ (modularJ τ) := by
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp (h _ (scaledPeriodPair4 τ μ hμ).ω₁_mem_lattice)
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp (h _ (scaledPeriodPair4 τ μ hμ).ω₂_mem_lattice)
  simp only [scaledPeriodPair4] at hpq hrs
  have hAlphaEq9 : α = p + q * τ := mul_right_cancel₀ hμ (by linear_combination -hpq)
  have hAlphaTauEq : α * τ = r + s * τ := mul_left_cancel₀ hμ (by linear_combination -hrs)
  have hq : q ≠ 0 := by
    rintro rfl
    exact hα p (by simpa using hAlphaEq9)
  have hQuadraticForm : (q : ℂ) * τ ^ 2 + (p - s) * τ - r = 0 := by
    rw [hAlphaEq9] at hAlphaTauEq
    linear_combination hAlphaTauEq
  have hdisc : (p + s) ^ 2 < 4 * (p * s - q * r) := by
    have hy := τ.im_pos
    have hTailBound : (q : ℝ) * (τ.re * τ.re - τ.im * τ.im) + (p - s) * τ.re - r = 0 := by
      simpa [pow_two] using congrArg Complex.re hQuadraticForm
    have hMapAux4 : (q : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (p - s) * τ.im = 0 := by
      simpa [pow_two] using congrArg Complex.im hQuadraticForm
    have hx : 2 * (q : ℝ) * τ.re + (p - s) = 0 := by
      have : τ.im * (2 * (q : ℝ) * τ.re + (p - s)) = 0 := by linear_combination hMapAux4
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    have hAux : ((p : ℝ) - s) ^ 2 + 4 * q * r + 4 * (q * τ.im) ^ 2 = 0 := by
      linear_combination (-4 * (q : ℝ)) * hTailBound + (2 * (q : ℝ) * τ.re + (p - s)) * hx
    have hpos : 0 < ((q : ℝ) * τ.im) ^ 2 := by
      have : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      positivity
    have hR : ((p : ℝ) + s) ^ 2 < 4 * (p * s - q * r) := by nlinarith
    exact_mod_cast hR
  obtain ⟨n, hn⟩ := exists_nonsquare_of_neg_discriminant hdisc
  refine nonsquare_fixed_point_j_integral !![s + n, r; q, p + n] ?_ τ ?_
  · rw [Matrix.det_fin_two_of]
    convert hn using 2
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination -hQuadraticForm

end ArithmeticResults

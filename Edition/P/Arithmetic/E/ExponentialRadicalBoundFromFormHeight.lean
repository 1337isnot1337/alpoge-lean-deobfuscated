/- Reading edition
Derives a radical bound with an exponential height factor for separable polynomials of
degree at least two from the squarefree form height family.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements
import P.Arithmetic.P.PolynomialValueHeightAndSieveCorollaries

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

open Polynomial

namespace ExponentialRadicalBoundFromFormHeight

theorem one_le_coeff_bound_of_ne_zero2 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem log_max_one_abs_le_log_height {c : ℤ} {H : ℕ} (hOneLeH : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hOneLeH hcR)

end ExponentialRadicalBoundFromFormHeight

open ExponentialRadicalBoundFromFormHeight in
theorem exp_radical_bound_of_form_height : ExponentialRadicalBoundFromFormHeight := by
  intro T hT f hsep hd H n hH a b hab hNonzero
  set d := f.natDegree
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have hOneLeH := one_le_coeff_bound_of_ne_zero2 hfNe hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := ArithmeticCore.PolynomialValues2.exp_radical_bound_of_form_bound (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => log_max_one_abs_le_log_height hOneLeH (hH i)) hab hNonzero
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2

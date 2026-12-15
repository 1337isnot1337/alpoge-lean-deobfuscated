/- Reading edition
Proves a vertical contour shift identity moving a smoothed logarithmic-derivative integral
from abscissa 2 to 3/5 while extracting the main residue term at s = 1.
-/

module

public import P.Zeta.S.SmoothedRampExplicitFormulaKernel
public import P.Zeta.R.RationalPoleCorrectionIntegral
public import P.Zeta.R.RegularizedLogDerivativeContourShift

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem LogDerivDecomposition.contour_shift_two_to_three_fifths (D : LogDerivDecomposition sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (2 + t * I) =
      rampMellinKernel ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := rampMellinKernel ξ h 1 / Fintype.card G with hc
  have hEvalEq : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.smoothedExplicitIntegrand σ ξ h s =
      LogDerivativeContourShift.regularizedIntegrand D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 hsAddOneNe
    have hsSubOneNe : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold LogDerivDecomposition.smoothedExplicitIntegrand LogDerivativeContourShift.regularizedIntegrand
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have hVertLineEq : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (x + t * I) =
      LogDerivativeContourShift.regularizedIntegrand D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine hEvalEq _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, hMUpper, hM⟩ := LogDerivativeContourShift.normalized_pole_integral_diff_eq_one
  obtain ⟨auxH, hEntropyUpper, hH⟩ := LogDerivativeContourShift.regularized_vertical_integrals_eq D σ hξ hh
  have e2 : ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (2 + t * I) =
      (∫ t : ℝ, LogDerivativeContourShift.regularizedIntegrand D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add auxH (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := hVertLineEq 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have hVertIntegralEq : ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, LogDerivativeContourShift.regularizedIntegrand D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add hEntropyUpper (hMUpper.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := hVertLineEq (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, hVertIntegralEq, hH]
  linear_combination c * hM

end ZetaTheory

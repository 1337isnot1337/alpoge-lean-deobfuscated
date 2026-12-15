/- Reading edition
For c > 0 and Re β > 0, the function exp(−c·eˣ)·e^(βx) is integrable on ℝ with integral
c^(−β)·Γ(β).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem integral_exp_exp_mul_eq_gamma (c : ℝ) (hc : 0 < c) (β : ℂ) (hβ : 0 < β.re) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) ∧
    ∫ x : ℝ, ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) = (c : ℂ) ^ (-β) * Gamma β := by
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (β - 1) * exp (-((c : ℂ) * t)) with hg
  have hIntegrandEq : ∀ x : ℝ, Real.exp x • g (Real.exp x) =
      ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) := by
    intro x
    have hExpNe : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
    simp only [hg, Complex.real_smul]
    rw [Complex.cpow_def_of_ne_zero hExpNe, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    push_cast
    rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm, mul_comm (x : ℂ)]
    congr 2
    ring
  have hIntegralEq : ∫ t in Set.Ioi (0 : ℝ), g t = (c : ℂ) ^ (-β) * Gamma β := by
    rw [hg, Complex.integral_cpow_mul_exp_neg_mul_Ioi hβ hc]
    congr 1
    rw [Complex.cpow_neg, one_div, Complex.inv_cpow]
    rw [Complex.arg_ofReal_of_nonneg hc.le]
    exact Real.pi_ne_zero.symm
  have hint : IntegrableOn g (Set.Ioi 0) := by
    by_contra h
    rw [MeasureTheory.integral_undef h] at hIntegralEq
    have h1 : (c : ℂ) ^ (-β) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
    exact mul_ne_zero h1 (Complex.Gamma_ne_zero_of_re_pos hβ) hIntegralEq.symm
  have hFunEq : (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) =
      fun x ↦ Real.exp x • g (Real.exp x) := funext fun x ↦ (hIntegrandEq x).symm
  refine ⟨?_, ?_⟩
  · rw [hFunEq]
    exact (integrable_comp_exp g).mpr hint
  · rw [hFunEq, integral_comp_exp g, hIntegralEq]

end HeckeAnalysis

end Deduction2

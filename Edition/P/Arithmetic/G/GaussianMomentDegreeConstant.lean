/- Reading edition
Evaluates the standard Gaussian fourth moment as three and deduces that every degree
theory satisfies the degree estimates with the explicit constant 2000.
-/

import P.Arithmetic.D.DegreeEstimatesConstantCriterion
import P.Auxiliary.G.GaussianEvenMomentBounds

section

noncomputable section
namespace ArithmeticCore.E.DegreeConstants
open AuxiliaryTheory

theorem gaussian_fourth_moment_eq_three : gaussianFourthMoment = 3 := by
  have h := AuxiliaryTheory.gaussian_even_moment_eq_doubleFactorial 2
  norm_num [Nat.doubleFactorial] at h
  simpa [AuxiliaryTheory.gaussianFourthMoment] using h

theorem gaussian_moment_constant_le_two_thousand : (3 + 4 * √gaussianFourthMoment) * Real.pi ≤ 2000 := by
  rw [gaussian_fourth_moment_eq_three]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four Real.pi_pos.le
      (by norm_num)
  linarith

theorem degree_estimates_two_thousand {A : ArithmeticModel} (d : DegreeTheory A) : d.DegreeEstimates 2000 :=
  degree_estimates_of_constant_bounds d gaussian_moment_constant_le_two_thousand (by norm_num)

end ArithmeticCore.E.DegreeConstants

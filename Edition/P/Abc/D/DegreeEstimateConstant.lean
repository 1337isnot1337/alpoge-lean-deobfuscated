/- Reading edition
Computes the fourth Gaussian moment as three via double factorials, bounds the
discretization constant (3 + 4√3)π by 2000, and concludes the degree estimates with
constant 2000.
-/

import P.Abc.D.DegreeEstimatesAssembly
import P.Auxiliary.G.GaussianEvenMomentBounds

section

noncomputable section
namespace ArithBounds.Abc.ExplicitConstants
open AuxiliaryTheory

theorem gaussianFourthMoment_eq_three : gaussianFourthMoment = 3 := by
  have h := AuxiliaryTheory.gaussian_even_moment_eq_doubleFactorial 2
  norm_num [Nat.doubleFactorial] at h
  simpa [AuxiliaryTheory.gaussianFourthMoment] using h

theorem discretization_constant_le : (3 + 4 * √gaussianFourthMoment) * Real.pi ≤ 2000 := by
  rw [gaussianFourthMoment_eq_three]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem degree_estimates_holds {A : ArithmeticModel} (d : DegreeTheory A) : d.DegreeEstimates 2000 :=
  degree_estimates_of_constants d discretization_constant_le (by norm_num)

end ArithBounds.Abc.ExplicitConstants

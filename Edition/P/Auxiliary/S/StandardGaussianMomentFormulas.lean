/- Reading edition
Computes even moments of the standard Gaussian as double factorials through the recursion
relating degree n+2 and degree n moments, and bounds the double factorial by a power.
-/

module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory

theorem integrable_pow_gaussianReal (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    simp [integrableExpSet_id_gaussianReal]
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 n

private theorem integrable_const_mul_gaussianPDF_pow (n : ℕ) (c : ℝ) :
    Integrable fun x : ℝ => c * (gaussianPDFReal 0 1 x * x ^ n) := by
  have h := integrable_pow_gaussianReal n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h.const_mul c

theorem gaussian_moment_add_two (n : ℕ) :
    ∫ z, z ^ (n + 2) ∂gaussianReal 0 1 = (n + 1) * ∫ z, z ^ n ∂gaussianReal 0 1 := by
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  have hDerivative (x : ℝ) : HasDerivAt (fun y => -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 2).neg.exp.const_mul
      (√(2 * Real.pi))⁻¹).neg using 1
    · ext y; simp [gaussianPDFReal, neg_div]
    · simp [gaussianPDFReal, neg_div]; ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => y ^ (n + 1)) (u' := fun y => (n + 1 : ℝ) * y ^ n)
    (fun x _ => by simpa using hasDerivAt_pow (n + 1) x) (fun x _ => hDerivative x)
    ((integrable_const_mul_gaussianPDF_pow (n + 2) 1).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((integrable_const_mul_gaussianPDF_pow n (-(n + 1))).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((integrable_const_mul_gaussianPDF_pow (n + 1) (-1)).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
  calc _ = ∫ x, x ^ (n + 1) * (x * gaussianPDFReal 0 1 x) := by congr 1; ext x; ring
    _ = _ := key
    _ = _ := by rw [← integral_neg, ← integral_const_mul]; congr 1; ext x; ring

theorem gaussian_even_moment_eq_doubleFactorial (k : ℕ) :
    ∫ z, z ^ (2 * k) ∂gaussianReal 0 1 = Nat.doubleFactorial (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, gaussian_moment_add_two, ih, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
      Nat.doubleFactorial_add_one]
    push_cast
    ring

theorem doubleFactorial_odd_le_pow (k : ℕ) : Nat.doubleFactorial (2 * k - 1) ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, show 2 * k + 2 - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one,
      pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))

end AuxiliaryTheory

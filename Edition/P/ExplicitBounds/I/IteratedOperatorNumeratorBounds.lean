/- Reading edition
Establishes a bounded polynomial numerator representation for the iterated differential
operator applied to A over Δ, with denominator Δ raised to 2δ⁵ + 1.
-/

import P.ExplicitBounds.I.IteratedDerivationsOfRationalExpressions
import P.ExplicitBounds.D.DerivationPolynomialDegreeBounds

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

private theorem scaled_sixth_power_le_tenth_power (x : ℝ) (hx : 0 ≤ x) : 3360 * x ^ 6 ≤ (x + 2) ^ 10 := by
  have h : 0 ≤ x ^ 10 + 20 * x ^ 9 + 180 * x ^ 8 + 960 * x ^ 7 + 8064 * x ^ 5 + 13440 * x ^ 4 +
      15360 * x ^ 3 + 11520 * x ^ 2 + 5120 * x + 1024 := by positivity
  nlinarith [h]

theorem iterated_derivative_numerator_bound : IteratedDerivativeNumeratorBound := by
  intro K _ _ δ Λ L M i Ω _ _ hDelta y A hM hA
  have hδ : 1 ≤ δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h
    · exfalso
      have hg : M.g = 1 := (Polynomial.Monic.natDegree_eq_zero M.monic).1
          (by have := M.degree; omega)
      have h1 := hM.1
      rw [hg] at h1
      simp [evalBivariate] at h1
    · exact h
  obtain ⟨hd, hd', hh⟩ := iterated_derivation_poly_bounds M hδ A hA.1 fun j => (hA.2 j).1
  refine ⟨modelDifferentialBlock M δ (2 * δ ^ 4) A, ?_, ?_⟩
  · have hL : 0 ≤ L := ((hA.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    have hΛ : 0 ≤ Λ := ((M.sized.1.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    refine sized_of_bivariate_house_norm_le (by positivity) hd hd' (hh.trans ?_)
    have hx : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have hDeltaEstimate := scaled_sixth_power_le_tenth_power (δ : ℝ) (by positivity)
    have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : (δ : ℝ) ^ 5 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have hDeltaPowMulNonneg : 0 ≤ (δ : ℝ) ^ 6 * Λ := by positivity
    calc Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * bivariateHouseNorm A
        ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (((2 * δ ^ 3 : ℕ) + 1) ^ 2 * Real.exp L) :=
          mul_le_mul_of_nonneg_left (bivariate_house_norm_le_of_sized hA) (Real.exp_pos _).le
      _ ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (Real.exp
          (2 * δ ^ 3 : ℕ) ^ 2 * Real.exp L) := by
          gcongr
          exact Real.add_one_le_exp _
      _ ≤ Real.exp (L + (δ + 2) ^ 10 * (Λ + 1)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hDeltaEstimate hΛ, mul_le_mul_of_nonneg_right h5 hΛ]
  · have h := iterated_derivation_eval_eq M i hDelta y hM δ (2 * δ ^ 4) A
    rwa [show δ * (2 * δ ^ 4) + 1 = 2 * δ ^ 5 + 1 by ring] at h

end ArithBounds.FunctionFieldReduction

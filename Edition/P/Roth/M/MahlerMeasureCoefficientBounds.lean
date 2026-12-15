/- Reading edition
Proves that a nonzero integer polynomial has Mahler measure at least one and bounds its
coefficients by that measure times two raised to the degree bound.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open Polynomial

private theorem abs_coeff_le_pow_mul_mahler_measure {k : ℕ} {P : ℤ[X]} (hk : P.natDegree ≤ k)
    (j : ℕ) : |(P.coeff j : ℝ)| ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure j (P.map (Int.castRingHom ℂ))
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at h1
  have h2 : (((P.map (Int.castRingHom ℂ)).natDegree.choose j : ℕ) : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (natDegree_map_le.trans hk))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (mahlerMeasure_nonneg _))

theorem mahler_measure_coeff_bounds : MahlerCoefficientBounds := by
  intro k P hP hk
  refine ⟨one_le_mahlerMeasure_of_ne_zero hP, ?_⟩
  unfold intSupNorm coefficientVector
  exact ciSup_le fun j => abs_coeff_le_pow_mul_mahler_measure hk j

end ArithmeticCore.Roth2.Subspace2

/- Reading edition
Proves rational linearity of the residue ratio by distributing scalar multiplication and
addition through the polynomial formed from a coefficient vector.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial

namespace RatioLinear

theorem coeff_vector_poly_smul_add {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end RatioLinear

theorem residue_ratio_smul_add : RatioLinear := by
  intro F _ _ d x₀ c u u'
  simp only [ProjectiveEstimates.LevelBounds.rootVariation]
  rw [RatioLinear.coeff_vector_poly_smul_add, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end ArithBounds.ProjectiveEstimates.LevelPolynomials

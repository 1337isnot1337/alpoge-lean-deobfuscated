/- Reading edition
Shows that the residue ratio is rationally linear in its direction vector by expanding the
polynomial formed from that vector’s coefficients.
-/

module
public import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial

namespace ResidueRatioLinearity

theorem sum_coeff_mul_pow_smul_add {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end ResidueRatioLinearity

theorem residue_ratio_linearity : ResidueRatioLinearity := by
  intro F _ _ d x₀ c u u'
  simp only [ArithmeticCore.One.residueRatio]
  rw [ResidueRatioLinearity.sum_coeff_mul_pow_smul_add, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

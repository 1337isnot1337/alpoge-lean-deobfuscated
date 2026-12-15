/- Reading edition
Clears denominators in a Bézout identity over the fraction field to express a nonzero
constant as a combination of a polynomial and its derivative.
-/

module
public import P.Consequences.P.PowerFreeValueDensityReductions

public section

namespace ArithmeticResults

open Polynomial

theorem separable_derivative_bezout_identity : SeparableDerivativeBezoutIdentity := by
  intro R K _ _ _ _ _ f hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨t, ht, hNormalization⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨C t * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors R) b, s * t,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hsa, hNormalization, ← derivative_map,
    Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  linear_combination (C (algebraMap R K s) * C (algebraMap R K t)) * hab

end ArithmeticResults

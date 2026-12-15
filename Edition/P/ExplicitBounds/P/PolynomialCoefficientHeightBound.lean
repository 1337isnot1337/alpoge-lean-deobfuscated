/- Reading edition
Bounds the logarithmic height of the coefficient vector of a nonzero polynomial over a
number field by the sum of heights of its coefficients divided by the leading coefficient.
-/

import P.ExplicitBounds.T.TupleHeightFromCoordinateHeights
import Mathlib.NumberTheory.Height.NumberField

section

namespace ArithBounds.ProjectiveEstimates.GrowthBounds4.ExplicitConstants2

open NumberField Height Module

namespace CoefficientHeight

theorem logHeight_coeffs_le_sum_normalized {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hLogHeightEq : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [hLogHeightEq, ← logHeight_comp_equiv Fin.revPerm]
  have hRevCoeff : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (HeightEstimates5.EffectiveMixedShimuraModelForm.normalized_tuple_height_bound F _ hRevCoeff).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end CoefficientHeight

end ArithBounds.ProjectiveEstimates.GrowthBounds4.ExplicitConstants2

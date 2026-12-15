/- Reading edition
Bounds the logarithmic height of a nonzero polynomial’s coefficient tuple by the sum of
individual heights after division by its leading coefficient.
-/

import P.Vojta.E.ExplicitInequalityAlias
import P.Vojta.H.HomogenizationAndRootHeightBounds

section

namespace ArithmeticCore.V.Bounded2.ExplicitInequalities2

open StatementData NumberField Height Module ArithmeticCore.V.Vojta

namespace ImplicitDerivativeHeightFromQuotient

theorem log_height_coeff_le_sum_normalized {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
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
  refine (ArithmeticCore.V.Bounded2.affine_height_subadditive F _ hRevCoeff).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end ImplicitDerivativeHeightFromQuotient

end ArithmeticCore.V.Bounded2.ExplicitInequalities2

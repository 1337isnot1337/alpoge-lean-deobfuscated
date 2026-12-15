/- Reading edition
Proves that a nonzero integer polynomial in two variables has coefficient l1 norm at least 1,
since any coefficient in its support is a nonzero integer with absolute value at least 1.
-/

import P.Roth.A.AuxiliaryPolynomialReductions

section

namespace ArithBounds.WeightedRothBounds
open ArithmeticCore ArithmeticCore.WeightedFormValues

theorem one_le_binaryPolyCoeffL1Norm_of_ne_zero {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ binaryPolyCoeffL1Norm F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold binaryPolyCoeffL1Norm
  exact h1.trans
      (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

end ArithBounds.WeightedRothBounds

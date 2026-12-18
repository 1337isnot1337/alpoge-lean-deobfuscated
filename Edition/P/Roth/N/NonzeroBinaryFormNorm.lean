/- Reading edition
Proves that the sum of absolute coefficients of a nonzero integral binary
polynomial is at least one. The theorem name
`one_le_padded_tensor_of_ne_zero2` mentions a padded tensor. No padded tensor
occurs in the statement, which bounds `binaryCoeffNorm`.
-/

module
public import P.Roth.P.ParameterReductionStepsMirror

@[expose] public section

namespace ArithmeticCore.Roth2

theorem one_le_padded_tensor_of_ne_zero2 {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ binaryCoeffNorm F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold binaryCoeffNorm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

end ArithmeticCore.Roth2

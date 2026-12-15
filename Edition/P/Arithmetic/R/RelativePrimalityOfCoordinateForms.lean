/- Reading edition
Deduces relative primality of the two homogeneous coordinate forms from the absence of
nonzero common zeros over an algebraic closure.
-/

module
public import P.Arithmetic.C.CoefficientDescentToSubfield
public import P.Arithmetic.B.BinaryFormCoprimalityByCommonZeros

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

theorem coordinate_forms_relPrime : FormsRelativelyPrime := fun F _ δ f =>
  rel_prime_of_no_common_nonzero_root F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end ArithmeticCore.UniformDegreeBound2

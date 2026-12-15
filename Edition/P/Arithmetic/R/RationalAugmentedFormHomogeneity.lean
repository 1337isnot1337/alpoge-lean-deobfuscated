/- Reading edition
Shows that multiplying the homogenization of an integer polynomial by the second variable
gives a homogeneous form of degree one greater.
-/

module
public import P.Arithmetic.R.RationalBinaryFormReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2
open NumberField

theorem rational_form_homogeneous : RationalFormHomogeneous := by
  intro g
  unfold yHomogenization
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) ((g.coeff i : ℤ) : 𝓞 ℚ)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end ArithmeticCore.PolynomialValues2

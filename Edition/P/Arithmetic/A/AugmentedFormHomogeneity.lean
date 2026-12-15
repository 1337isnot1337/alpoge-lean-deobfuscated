/- Reading edition
Proves that the augmented homogenization of a polynomial over a number field’s ring of
integers is homogeneous of degree one above its natural degree.
-/

module
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2
open NumberField

theorem augmented_homogenization_homogeneous : NumberFieldFormHomogeneous := by
  intro F _ _ g
  unfold augmentedHomogenization2
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end ArithmeticCore.PolynomialValues2

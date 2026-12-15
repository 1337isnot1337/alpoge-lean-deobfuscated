/- Reading edition
Constructs a Bézout identity for the dehomogenized sheared squarefree form and its
derivative with an explicit logarithmic house bound on the resulting constant.
-/

import P.NumberFields.B.BinaryFormRadicalReductionStatementsPart3
import P.Arithmetic.B.BinaryFormShearIdentitiesPart2
import P.Arithmetic.S.SquarefreenessUnderShearingPart2
import P.Arithmetic.B.BinaryDehomogenizationCoefficientsPart2
import P.Arithmetic.S.SquarefreeDehomogenizationSeparabilityPart2
import P.Arithmetic.S.SeparablePolynomialBezoutHeightPart2
import P.Arithmetic.B.BinaryFormBezoutHeightReductionPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.Gadget

theorem exists_bounded_shear_bezout : BoundedShearBezout := by
  intro F _ _ q j G B hq hG hsq hDegree hB hNonsing
  have hShearEq : shearPolynomial j G = shearMatrix (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hBinaryProp, -⟩ := shear_identities (𝓞 F) (j : 𝓞 F) G
  have hSquarefree : Squarefree (map (algebraMap (𝓞 F) F) (shearPolynomial j G)) := by
    rw [hShearEq, hBinaryProp, map_natCast]
    exact squarefree_shear_of_identities shear_identities F _ _ hsq
  exact binary_bezout_from_univariate_bounds dehomogenize_coeff_and_map dehomogenize_degree_and_separable separable_bezout_height_bound F q (shearPolynomial j G) B hq (hhom q hG) hSquarefree hDegree hB hNonsing

end ArithmeticCore.NumberFields.CoordDual

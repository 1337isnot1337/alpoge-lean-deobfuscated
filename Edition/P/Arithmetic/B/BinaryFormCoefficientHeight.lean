/- Reading edition
Defines the height of a bivariate polynomial over a number field as the sum of the heights
of its coefficients.
-/

import P.Arithmetic.W.WittVectorConstantCoefficient
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity

namespace ArithmeticCore.BinaryFormRootHeights
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def multivariateCoeffHeightSum (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, StatementData.ht (P.coeff m)
end

end ArithmeticCore.BinaryFormRootHeights

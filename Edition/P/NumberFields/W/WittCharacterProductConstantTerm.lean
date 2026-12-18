/- Reading edition
Shows that the product of Witt character series has constant coefficient one when the
initial character coefficient is one.
-/

import P.NumberFields.W.WittCharacterDualityCriteria

namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality MvPolynomial

theorem constant_coeff_character_product : CharacterConstantCoeffOne := by
  intro p _ ι _ dep c K _ y hc
  rw [wittCharacterProduct, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_witt_character_series, constantCoeff_X, wittCharacterSeries_apply_zero hc]

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality

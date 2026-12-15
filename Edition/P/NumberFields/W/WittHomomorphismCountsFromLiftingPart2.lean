/- Reading edition
Combines a degree upper bound, a discriminant error estimate and a valuation bound for
nonunit images to obtain Witt homomorphism counting estimates.
-/

import P.NumberFields.W.WittHomCountByNumberFieldDegreePart2
import P.NumberFields.N.NonunitWittHomCountByNormValuationPart2
import P.NumberFields.W.WittLiftCountAndDiscriminantErrorPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

theorem witt_hom_counting_bounds : WittCountBoundsFromLifting := fun prime lift _ _ _ =>
  ⟨fun P s => card_witt_homs_le_degree P s, fun P => degree_le_witt_card_add_discr_error lift P,
    fun P a s ha hs => card_nonunit_homs_le_norm_valuation prime P a s ha hs⟩

end ArithmeticCore.NumberFields

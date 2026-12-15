/- Reading edition
Compares Witt coefficients to identify evaluation of a branch selector in characteristic p
with the character series of an iterated Frobenius image.
-/

import P.NumberFields.W.WittCharacterDualityCriteriaPart2
import P.CoordinateModels.W.WittVariableCoordinatesAndSlotDegrees

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies MvPolynomial

theorem branch_selector_evaluation : BranchSelectorEvaluation := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [algHom_branchSelector, Algebra.algebraMap_self, RingHom.id_apply]
  refine wittCharacterSeries_congr_coeff (fun k hk => ?_) x
  rw [WittVector.map_coeff, iterFrob_wittVars_coeff hp l i hk, RingHom.coe_coe, map_pow, ev_X, iterateWittFrobenius,
    iterate_frobenius_coeff3 hp]
  rfl

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality

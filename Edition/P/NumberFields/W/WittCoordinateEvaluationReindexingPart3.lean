/- Reading edition
Uses the polynomial evaluation law for renamed variables to identify evaluation after Witt
coordinate reindexing with evaluation on the reindexed family.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteriaPart3

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem ev_reindex_witt_coordinates : WittCoordinateEvaluationReindexing := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

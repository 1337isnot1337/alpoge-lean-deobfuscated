/- Reading edition
Applies the Frobenius lift compatibility with the identity matrix to show that the
Frobenius lift of an intersection U ⊓ U′ equals the intersection of the individual lifts
at every prime.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem lift_inf_compat : LiftInfCompat := by
  intro A ℓ U U'
  have h := A.B.frobeniusLift_comap ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SubmoduleModel.Sub.comap_one] using h

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

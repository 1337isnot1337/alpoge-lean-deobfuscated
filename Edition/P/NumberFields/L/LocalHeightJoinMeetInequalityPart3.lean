/- Reading edition
Combines preservation of meets by Frobenius lifts with a local height inequality to bound
the height discrepancy by the local join defect.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

private theorem frobeniusLift_inf (A : LocalExpansionData) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.placeImage q (S ⊓ S') = A.B.placeImage q S ⊓ A.B.placeImage q S' := by
  classical
  simpa only [SubmodulePresentations.castMatrix_one, SubmoduleModel.Sub.comap_one] using A.B.frobeniusLift_comap q 1 S S'

private theorem globalMapDefect_fromCols_blockSum_eq_rel (A : LocalExpansionData) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localMapDefect q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.blockSum S') =
      (A.B.pl q).T.rel (A.B.placeImage q (S ⊔ S')) (A.B.placeImage q S ⊔ A.B.placeImage q S') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [ArithmeticModel2.localMapDefect, cast, A.B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]

private theorem rel_frobeniusLift_sup_ne_top_of_generated (A : LocalExpansionData) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.Generated S)
    (hS' : A.Generated S') : (A.B.pl q).T.rel (A.B.placeImage q (S ⊔ S')) (A.B.placeImage q S ⊔ A.B.placeImage q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.blockSum S')
      (SubmoduleModel.Generated.blockSum hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← globalMapDefect_fromCols_blockSum_eq_rel]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem local_height_join_meet_bound : LocalHeightJoinMeetBound := by
  intro A q S S' n hS hS'
  simp only [ArithmeticModel2.localHeight, ArithmeticModel2.localJoinDefect, frobeniusLift_inf]
  exact Closed2.heightAt_submodular (A.B.pure2 q S).1 (A.B.pure2 q S').1 (A.B.pure2 q _).1
    ((A.B.placeImage q).mono.le_map_sup S S') (rel_frobeniusLift_sup_ne_top_of_generated A q hS hS') n.pt.2

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates

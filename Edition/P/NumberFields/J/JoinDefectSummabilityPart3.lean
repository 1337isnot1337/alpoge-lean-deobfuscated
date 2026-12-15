/- Reading edition
Expresses the local defect of the summing matrix [1 1] as a relative height of lifted
joins. Finiteness of the global defect then gives pointwise finiteness and summability of
log ℓ-weighted join defects.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

namespace JoinDefectSummable

theorem localTau_add_eq_rel_lift_sup (A : LocalExpansionData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localMapDefect ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.placeImage ℓ U ⊔ A.B.placeImage ℓ U') := by
  have cast : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [ArithmeticModel2.localMapDefect, cast, A.B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2]

theorem globalMapDefect_join_ne_top (A : LocalExpansionData) {U U' : A.M.Sub Unit} (hU : A.Generated U) (hU' : A.Generated U') :
    A.B.globalMapDefect (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.blockSum U') ≠ ∞ :=
  A.dg.summable _ _ (SubmoduleModel.Generated.blockSum hU hU')

theorem ne_top_of_weighted_tsum {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summable_of_weighted_tsum {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end JoinDefectSummable

open JoinDefectSummable in
theorem summable_log_mul_local_join_defect : JoinDefectSummable := by
  intro A U U' hU hU'
  have h := globalMapDefect_join_ne_top A hU hU'
  simp only [ArithmeticModel2.globalMapDefect, localTau_add_eq_rel_lift_sup] at h
  exact ⟨ne_top_of_weighted_tsum h, summable_of_weighted_tsum h⟩

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

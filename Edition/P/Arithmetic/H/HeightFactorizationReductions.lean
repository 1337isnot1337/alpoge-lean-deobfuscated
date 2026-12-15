/- Reading edition
Assembles bounds for auxiliary assignments, existence of relation data and the reduction
to bounded inputs into a conditional proof of the height elimination factorization
statement.
-/

import P.Arithmetic.A.AuxiliaryRelationDataAndBounds
import P.Arithmetic.R.RelationDegreeAndHouseBounds

namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination

theorem discr_log_at_least_one : DiscrLogAtLeastOne := fun F _ _ => ArithmeticCore.HeightElimination.one_le_lD2 F

theorem five_le_aux_param_threshold (d r : ℕ) : (5 : ℝ) ≤ auxParamThreshold d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ auxParamThreshold d r := by
    simp only [auxParamThreshold, cubicDegreeBound2]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem factorization_of_bounded_construction (hLocalAux2 : DiscrLogAtLeastOne) (hIntermediate8 : Bounded2) (hBoundAux9 : Construction3) : IntegralTupleConstruction auxParamThreshold := by
  intro F _ _ d r hd hr δ x hDeltaPos hδ1 _ _ hGapLe hEventually17
  subst hd
  have hl : 1 ≤ onePlusLogAbsDiscriminant F := hLocalAux2 F
  have h5 : (5 : ℝ) ≤ auxParamThreshold (finrank ℚ F) r * onePlusLogAbsDiscriminant F :=
    le_trans (five_le_aux_param_threshold _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, hXZero, hX1, hwX, hXBound, hXProp⟩ := hIntermediate8 F x δ hDeltaPos.le hδ1 hGapLe (le_trans h5 hEventually17)
  obtain ⟨z, hz⟩ := hBoundAux9 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X hXZero hX1 hwX hXProp (le_trans hEventually17 hXBound)
  exact ⟨StatementData.ht X, z, hXBound, hz⟩

theorem assignment_bounds_of_components (hHeightEstimates : RelationAssignmentVanishes) (hU : AssignmentHouseBounds) (hL : AssignmentNormBounds) : RelationAssignmentBounds := by
  intro F _ _ r hr δ X R hRRestrict hg hEventually17
  obtain ⟨uWitness, hImportedAux, hunit, hUSpec⟩ := hU F r hr X R hRRestrict hEventually17
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R hRRestrict hg hEventually17
  exact ⟨hHeightEstimates F r R, ⟨hc, hm⟩, uWitness, hImportedAux, hunit, hUSpec, hnc, hlo, hhi⟩

theorem construction_of_relation_data (hR : BoundedRelationDataExistence) (hS : RelationAssignmentBounds) : Construction3 := by
  intro F _ _ r hr δ X hXZero hX1 hwX hg hEventually17
  obtain ⟨R, hRRestrict⟩ := hR F r hr X hXZero hX1 hwX
  exact ⟨auxVarValues R, hS F r hr δ X R hRRestrict hg hEventually17⟩

theorem factorization_of_arithmetic_inputs (hLSuccEq : LogHouseNormProperties) (hMk : MinkowskiIdealElement) (hDivAux : HeightNormFormula) (hSplitData : RadicalHeightBound)
    (hSo : PowerFactorizationLogBound) (hBAux5 : BezoutRelationBound) (hHL : DegreeEstimates) (hPN : QuadMapRadicalBound) (hTrans : IterateReturnBound) (hHeightEstimates : RelationAssignmentVanishes)
    (hPointMem2 : QuadHeightReduction) (hIntermediate8 : LargeDefectReduction) (hComparison2 : FractionRepresentationReduction) (hSp : SplitReduction) (hFStep : PowerTwistReduction)
    (hInputData2 : RelationDataExistenceReduction) (hSU : AssignmentHouseBoundsReduction) (hSL : AssignmentNormBoundsReduction) : IntegralTupleConstruction auxParamThreshold :=
  factorization_of_bounded_construction discr_log_at_least_one (hIntermediate8 (hPointMem2 hHL) hPN hTrans)
    (construction_of_relation_data (hInputData2 (hComparison2 hMk hDivAux hLSuccEq) hSplitData (hSp hSo hMk hLSuccEq) (hFStep hMk hLSuccEq) hBAux5) (assignment_bounds_of_components hHeightEstimates (hSU hLSuccEq) (hSL hLSuccEq)))

end ArithmeticCore.F

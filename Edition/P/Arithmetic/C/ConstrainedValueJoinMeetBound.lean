/- Reading edition
Proves nonnegativity of the join defect away from a prime and bounds constrained values
plus this defect by the join and meet values plus four.
-/

import P.Arithmetic.L.LocalArithmeticEstimateStatements
import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

theorem local_penalty_nonneg {A : ArithmeticModel} (d : DegreeTheory A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.Generated S)
    (hT : A.Generated T) : 0 ≤ joinDefectAwayFrom A q S T := by
  have h : Real.log q * A.localJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S T := by
    have h' := (LocalRelations.summable_log_mul_join_defect d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold joinDefectAwayFrom Preliminaries.globalJoinDefect
  linarith

theorem valuation_matrix_bounds : ConstrainedValueSupermodularityBound := by
  intro A d q n S T hS hT
  refine ⟨local_penalty_nonneg d q hS hT, ?_⟩
  have hSTSpec := d.degree_defect_bound hS hT
  have hb := ArithmeticModel.localHeight_sup_inf_lower q d hS hT n
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb hLogQNonneg
  simp only [Fintype.card_unit, Nat.cast_one] at hSTSpec
  unfold constrainedValue joinDefectAwayFrom Preliminaries.globalJoinDefect
  linarith [hb', hSTSpec]

end ArithmeticCore.E.IsAdmissibleZeta

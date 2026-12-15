/- Reading edition
Combines nonnegativity of the total local defect with a global weighted defect estimate to
establish the valuation pairing lower bound for C ≥ 186.
-/

module

public import P.Auxiliary.E.EventualDegreeConditionFromDefect
public import P.Auxiliary.O.OffsetEvaluationSlopeEstimates
public import P.Auxiliary.E.EvaluationDefectSumBound
public import P.ZeroEstimates.S.SectionDefectsAndGoodReduction

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem valuationPairingLowerBound_of_le {C : ℝ} (hC : 90 + 96 ≤ C) : d.ValuationPairingLowerBound C := by
  intro k E h₀
  refine ⟨EvaluationDefects.totalLocalDefect E, EvaluationDefects.total_local_defect_nonneg E,
    fun s => EvaluationDefects.sum_defect_log_le_global_bound d E (section_degree_and_defect_of_bounds d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact EvaluationDefects.generic_fiber_pairing_lower_bound d E ℓ h₀ hu hoff fin hz

end ZeroEstimates.BoxEstimates

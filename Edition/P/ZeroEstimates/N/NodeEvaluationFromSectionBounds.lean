/- Reading edition
Combines the section degree and defect bound with fiber degree and reduction error
estimates to obtain the node evaluation bound for C ≥ 1856.
-/

module

public import P.Auxiliary.E.EventualDegreeBoundProperty
public import P.Auxiliary.D.DiscriminantNodeErrorBounds
public import P.ZeroEstimates.S.SectionDefectsAndGoodReduction

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem nodeEvaluationBound_of_le {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.NodeEvaluationBound C := by
  intro k E p hp
  obtain ⟨hD, hDEstimate⟩ := PrimeDefects2.fiber_degree_and_reduction_error_bound d E (by norm_num : (0 : ℝ) ≤ 90)
    (section_degree_and_defect_of_bounds d le_rfl) hC hp
  exact ⟨ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin (PrimeDefects2.cast_coprime_pair_ne_zero ℚ hp), hD, hDEstimate⟩

end ZeroEstimates.BoxEstimates

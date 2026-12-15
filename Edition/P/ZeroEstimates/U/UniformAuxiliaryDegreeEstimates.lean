/- Reading edition
Combines the discretization, box defect, disjoint block and related degree bounds into a
uniform collection of estimates with constant 2000.
-/

module

public import P.ZeroEstimates.G.GaussianDiscretizationDegreeBound
public import P.ZeroEstimates.B.BoxDefectLowerEstimate
public import P.ZeroEstimates.S.SectionDefectsAndGoodReduction
public import P.ZeroEstimates.P.ProductSectionEvaluationBounds
public import P.ZeroEstimates.L.LocalEvaluationDegreeEstimates
public import P.ZeroEstimates.N.NodeEvaluationFromSectionBounds
public import P.ZeroEstimates.V.ValuationPairingFromSectionDefects
public import P.ZeroEstimates.F.FourPointAbcErrorEstimate
public import P.ZeroEstimates.D.DisjointBlockAdjustedDegree

@[expose] public section

namespace ZeroEstimates.BoxEstimates

theorem degree_estimates_with_constant_2000 : ∀ (A : AuxiliaryTheory.ArithmeticModel) (d : AuxiliaryTheory.DegreeTheory A), d.DegreeEstimates 2000 := fun _ d =>
  { nonneg := by norm_num
    scaledPartitionFamily := discretization_bound_of_step_estimate d gaussian_discretization_const_le
    box := boxDefectLowerBound_of_le d (by norm_num)
    disjointBlock := disjointBlockDegreeBound_of_le d (by norm_num)
    evaluationDegree :=    evaluationDegreeBound_of_le d (by norm_num)
    localEvaluation :=    localEvaluationBounds_of_le d (by norm_num)
    goodReduction := good_reduction_of_section_bounds d (by norm_num)
    node := nodeEvaluationBound_of_le d (by norm_num)
    localPairScore := valuationPairingLowerBound_of_le d (by norm_num)
    fourPointAbc := fourPointAbcBound_of_le d (by norm_num) }

end ZeroEstimates.BoxEstimates

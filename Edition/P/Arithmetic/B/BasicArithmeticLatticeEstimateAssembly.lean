/- Reading edition
Combines weighted relation inequalities, degree estimates, exceptional prime bounds,
reduction estimates and Gaussian filtration estimates into a single conjunction.
-/

module

public import P.Arithmetic.F.FiltrationStepAndDistanceEstimates

@[expose] public section

noncomputable section

namespace ArithmeticCore.E.Preliminaries

def basicArithmeticLatticeEstimates : Prop :=
  hKPow ∧ WeightedShiftedRelationTriangle ∧ degreeAndJoinDefectBounds ∧ hWLe3 ∧ extendLie ∧ PrimeSubsetSelection ∧ ConjugationEstimates ∧ ReductionSupInfDistBound ∧ hVolumeBound ∧ UnipotentCriterion ∧ totalVGram ∧ HasBoundedEqualityExpansion ∧ reducedFiltrationStepEstimate

theorem estimate_of_reduced_filtration : reducedStepFromStepEstimate := fun h A P y w v e r b hBase hr hl hd => h _ (A.restrictValue P y) w v e r b hBase hr hl hd

theorem assemble_basic_lattice_estimates (e1 : hKPow) (e2 : WeightedShiftedRelationTriangle) (one_le_I_two : degreeAndJoinDefectBounds) (hWLowerBound : evalDegreeFromPairBounds) (mk : extendLie) (exists_homogeneous_form2 : PrimeSubsetSelection) (hMeasureEq2 : conjugationReduction) (r1 : ReductionSupInfDistBound)
    (r2 : evalReductionFromSupInf) (map_uniformizer_lt_one_not_over : UnipotentCriterion) (binaryEncode : totalVGram) (exists_bezout_on_zero_locus : stepEstimateFromGaussianTailBounds) : basicArithmeticLatticeEstimates :=
  have w := hWLowerBound one_le_I_two
  have n := exists_bezout_on_zero_locus map_uniformizer_lt_one_not_over binaryEncode
  ⟨e1, e2, one_le_I_two, w, mk, exists_homogeneous_form2, hMeasureEq2 mk one_le_I_two w, r1, r2 r1, map_uniformizer_lt_one_not_over, binaryEncode, n, estimate_of_reduced_filtration n⟩

end ArithmeticCore.E.Preliminaries

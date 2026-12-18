/- Reading edition
Proves hardFineApprox by contradiction. Failure would yield diagonal and
permutation approximation hypotheses that cannot hold together.
-/

module

public import P.Auxiliary.C.ContradictionFromProjectiveLevelBound
public import P.Auxiliary.N.NegatedHardFineApproxConsequences

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct

theorem hard_fine_approx : hardFineApprox :=
  Classical.byContradiction fun h => false_of_diagonal_and_permutation_hypotheses (FourPointObstruction.diagonalApproximation_of_not_hardFineApprox h)
      (FourPointObstruction.permutationApproximation_of_not_hardFineApprox h)

end AuxiliaryTheory.SignedSumProduct

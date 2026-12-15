/- Reading edition
Proves the hard fine-approximation property by contradiction, combining the diagonal and
permutation approximation hypotheses deduced from its negation with the signed sum-product
contradiction.
-/

module
public import P.Auxiliary.S.SignedSumProductContradictionPart2
public import P.Auxiliary.F.FourPointObstructionFromApproxPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct

theorem hard_fine_approx : hardFineApprox := by
  by_contra h
  exact off_lines_criterion (ProductExpansion.obstruction_of_not_hardFineApprox h) (ProductExpansion.cubeCover_of_not_hardFineApprox h)

end AuxiliaryTheory.SignedSumProduct

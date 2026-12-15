/- Reading edition
Derives hardness of fine approximation by combining a four-point obstruction and a cube
cover obtained from the failure of hardness.
-/

module

public import P.Auxiliary.C.ContradictionFromProjectiveLevelBound
public import P.Auxiliary.N.NegatedHardFineApproxConsequences

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct

theorem hard_fine_approx : hardFineApprox :=
  Classical.byContradiction fun h => off_lines_criterion (FourPointObstruction.obstruction_of_not_hardFineApprox h) (FourPointObstruction.cubeCover_of_not_hardFineApprox h)

end AuxiliaryTheory.SignedSumProduct

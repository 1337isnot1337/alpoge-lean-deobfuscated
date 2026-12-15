import RationalAbc.Transfers.Relation

/-!
# Assembling the full-grid transfers

All three inputs to terminal_of_transfers have proofs here. The grid
extension hypotheses below concern passage from a finite grid to every
integer point, a separate step from testing the entire finite grid.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M86123 · lines 67–119 · assembled
theorem terminal_vanishing : TerminalReduction :=
  terminal_of_transfers relation_transfer factor_transfer copy_transfer

-- Project 11 · P.M86123 · lines 121–166 · assembled
theorem local_reduction : LocalReduction :=
  fixed_reduction terminal_vanishing

-- Project 11 · P.M86123 · lines 246–249 · recursive grid extension explicit
theorem preliminary_transfer_of_grid (hRec : GridExtension recursiveGridBound) :
    PreliminaryTransfer :=
  uniform_preliminary_selection hRec local_reduction

-- Project 11 · P.M12451 · lines 25–28 · specialized to rational abc
theorem uniform_prime_selection_of_grids (hRec : GridExtension recursiveGridBound)
    (hGrid : GridExtension factorialGridBound)
    (hLocal : UniformLocalSelection (scaledGrowth explicitGrowth)) (bridge : PointwiseTransfer) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope explicitGrowth) :=
  uniform_prime_selection_of_local hRec local_reduction hGrid hLocal bridge

end RationalAbcReading.Preliminary

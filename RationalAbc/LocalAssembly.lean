import RationalAbc.FullTransfers
import RationalAbc.RuleRescaling

/-!
# Assembling uniform selection with an arbitrary raw growth bound

The two local estimates must use one model. Both grid extensions
and the pointwise bridge are still explicit inputs.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M12451 · lines 25–28 · model data bundled
theorem uniform_prime_selection_of_rules (D : LocalLengthModel) (hD : LocalLengthEstimate D)
    {L : ℕ → ℕ → ℕ} (hL : RawRuleEstimate D L)
    (hRec : GridExtension recursiveGridBound) (hGrid : GridExtension factorialGridBound)
    (bridge : PointwiseTransfer) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope L) :=
  uniform_transfer bridge _ (preliminary_transfer_of_grid hRec hGrid _ (uniform_local_selection D hD L hL))

end RationalAbcReading.Preliminary

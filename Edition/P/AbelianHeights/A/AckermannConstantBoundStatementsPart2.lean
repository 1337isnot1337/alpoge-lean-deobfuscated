/- Reading edition
States that the product level, scaled growth parameter and theta relation counting bound
are each dominated by the Ackermann-type function ack(12, n+5) at suitable arguments.
-/

import P.AbelianHeights.A.AckermannHeightBoundAssembly
import P.Periods.E.ExplicitBoundsBelowAckermannPart2
import P.Periods.T.ThetaIdealConjugationAndRationality
import P.Periods.E.ExplicitThetaFrameHeightParameters

namespace ArithmeticCore.AbelianHeights2

def productLevelAckBound : Prop :=
  ∀ g : ℕ, PeriodLatticeRealization.productLevel g 2 (PeriodLatticeRealization.thetaDimensionLevelTwo g) ≤ FaltingsHeightBounds.shiftedAck 10 g

def scaledGrowthAckBound : Prop :=
  ∀ g : ℕ, PeriodLatticeRealization.levelBound5 g ≤ FaltingsHeightBounds.shiftedAck 10 g

def relationCountAckBound : Prop :=
  ∀ g M : ℕ, PeriodLatticeRealization.thetaRelationCountingBound g M ≤ FaltingsHeightBounds.shiftedAck 10 (g + M)

end ArithmeticCore.AbelianHeights2

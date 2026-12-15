/- Reading edition
Combines intermediate frame and valuation estimates to prove the leading-chart height
inequality with block log-height, defect log-sum, and degree error terms.
-/

import P.Arithmetic.B.BlockMinorExchangeInequality
import P.Arithmetic.W.WeightedBlockMinorSelection
import P.Arithmetic.F.FrameSeparationFromWeightedMinors
import P.Arithmetic.I.InfinitePlaceFrameSelection
import P.Arithmetic.F.FinitePlaceFrameSelection
import P.Arithmetic.G.GlobalFrameSelectionHeightBound

namespace ArithmeticCore.WeightedCopyFamily

theorem lead_frame_height_ineq_holds : frameSelectionHeightBound :=
  parametrizationPoles.frame_height_bound_of_place_bounds (parametrizationPoles.infinite_frame_bound_of_separation (parametrizationPoles.separation_of_weighted_selection (parametrizationPoles.weighted_selection_of_exchange parametrizationPoles.block_minor_exchange_bound)))
    (parametrizationPoles.finite_frame_bound_of_separation (parametrizationPoles.separation_of_weighted_selection (parametrizationPoles.weighted_selection_of_exchange parametrizationPoles.block_minor_exchange_bound)))

end ArithmeticCore.WeightedCopyFamily

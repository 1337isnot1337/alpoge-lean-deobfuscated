/- Reading edition
Combines height transfer, auxiliary vanishing, generator existence and definability
results to establish that tangent systems admit either an auxiliary polynomial or bounded
tangent generators.
-/

import P.Arithmetic.Q.QuotientSizeBoundPart2
import P.Arithmetic.H.HouseOfOneAndMaximalIndexPart2
import P.Arithmetic.P.PointBoundFromAuxiliaryEstimatesPart2
import P.Arithmetic.E.ExceptionalSetFieldTransferPart2
import P.Arithmetic.S.SmallSolutionHeightBoundPart2
import P.Arithmetic.C.CertificateLevelSizeEstimatePart2
import P.Arithmetic.S.ScaledPointBoundAssemblyPart2

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound

theorem auxiliary_alternative_holds : ScaledPointBound :=
  rounding_balance_identity (point_bound_from_aux quot_of_size_bound direction_selection) exceptional_transfer small_solution_height_bound level_size_estimate

end ArithmeticCore.PointBounds2

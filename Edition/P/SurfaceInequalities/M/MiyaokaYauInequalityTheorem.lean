/- Reading edition
Combines all proven steps to show that three times the top Chern term times H·H is at most
the square of H paired with the top class.
-/

import P.SurfaceInequalities.I.InequalityAssemblyFromSteps
import P.SurfaceInequalities.F.FinalCaseAnalysisInequalities
import P.SurfaceInequalities.S.SmallVectorDimensionReductionProof
import P.SurfaceInequalities.H.HodgeIndexDiscriminantBounds
import P.SurfaceInequalities.P.PlaneHeightFromFormExpansion
import P.SurfaceInequalities.S.SlopeRatioTopDegreeBound
import P.SurfaceInequalities.L.LineClassQuadraticIdentity
import P.SurfaceInequalities.C.ConcaveFiltrationDefectInduction

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

theorem bogomolov_miyaoka_yau_ineq : TopCharacteristicQuadraticBound :=
  combined_bound2 index recursive_bound_holds first slope_bound_of_index bounded_fibers_of_index bogomolov_reduction_holds scheme_inputs_assembly_holds

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

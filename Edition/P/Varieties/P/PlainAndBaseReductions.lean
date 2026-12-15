/- Reading edition
Defines a structure recording reductions from the imported assumptions to the plain height
result and from geometric hypotheses to the base statement.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.A.AdaptedFrameIntegralityStatements
import P.Varieties.H.HypothesisPackagesAndMainAssembly

namespace ProjectiveVarieties2.K

structure ReductionSteps3 : Prop where
  plain : ImportedAssumptions → ControlFromVanishingBounds → HeightResults.ControlFromVanishingBounds
  base : D.GeometricHypotheses → B.IntegralLogTensorExpansion → RationalFrameIntegrality → HeightResults.Base

end ProjectiveVarieties2.K

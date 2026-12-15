/- Reading edition
Packages analytic and valuation-theoretic inputs as implications among compactness, local
frames, kernel data and height control statements leading to the derivation estimates and
coefficient bounds.
-/

import P.Varieties.G.GenericPointHeightAndFinitenessCriteria
import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

open ArithmeticCore ProjectiveVarieties2.B

namespace ProjectiveVarieties2.D

structure DescentHypotheses : Prop where
  tailEstimate2 : DirectionsIncluded → ImportedLogarithmicSpecialAck.ValuationCoverCompactness → LogTensorInversionBound → LogExpansionDescends → DualBasisSpecializationBound → DerivativeFrameBoundCriterion
  tailKernelData : DirectionsIncluded → ImportedLogarithmicSpecialAck.ValuationCoverCompactness → ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian → ValuationContainmentBound → JacobianDeterminantCriterion
  frameCompatibility : DirectionsIncluded → ImportedLogarithmicSpecialAck.Frames2 → AdjoinHeightControl → JacobianDeterminantCriterion → GenericHeightBoundHolds
  height_extension_bound : ImportedLogarithmicSpecialAck.AlgebraicSpecializationHeightBound → AlgebraicHeightComparison
  bounded_height_finiteness : DirectionsIncluded → ImportedLogarithmicSpecialAck.SimpleRootSpecializationLift → ImportedLogarithmicSpecialAck.BoundedRationalFunctionFiniteness → BoundedHeightFiniteness3

end ProjectiveVarieties2.D

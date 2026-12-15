/- Reading edition
Defines a structure bundling three implications that yield the logarithmic criterion, the
polynomial criterion and the kernel criterion from integral derivation models, derivation
criteria and valuation compactness data.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.A.AnalyticAbcAssemblyChain

open ArithmeticCore ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2.B

structure ReductionImplications : Prop where
  hDerivCriteria3 : Log2.ExistsModelForHomogeneousFamily → SmoothHypersurfaces2.DerivationCriteria → DerivationFrameCover
  polynomialCriterion : ImportedLogarithmicSpecialAck.ExistsLogPairRetraction → SmoothHypersurfaces2.DerivationCriteria → LogDerivativeAdjoinDescent
  kernelCriterion : ImportedLogarithmicSpecialAck.ValuationCoverCompactness → SmoothHypersurfaces2.ValuationCompactness → ValuationContainmentBound → LogTensorInversionBound → DualBasisSpecializationBound

end ProjectiveVarieties2.B

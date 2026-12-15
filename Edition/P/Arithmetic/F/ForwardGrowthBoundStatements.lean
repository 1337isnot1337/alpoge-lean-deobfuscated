/- Reading edition
Defines four propositions requiring bounds after a forward growth step, including implicit
derivative heights, polynomial kernels, and inverses at roots.
-/

module
public import P.Vojta.Q.QuantitativeEliminationInterfaces
public import P.Vojta.W.WittIdentityAndHeightTransferHypotheses

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

def QuotientHeightBoundAfterForwardStep : Prop := holdsAfterForwardStep QuotientHeightBound

def ImplicitDerivativeHeightBoundAfterForwardStep : Prop := holdsAfterForwardStep Lang2.ImplicitDerivativeHeightBound

def BoundedPolynomialKernelAfterForwardStep : Prop := holdsAfterForwardStep boundedLinearSolution

def BoundedInverseAtRootAfterForwardStep : Prop := holdsAfterForwardStep BoundedInverseAtRoot

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

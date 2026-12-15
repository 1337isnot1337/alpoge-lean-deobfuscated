/- Reading edition
Defines four propositions requiring quotient height, root height, kernel, and inverse
bounds to hold after every forward growth step.
-/

import P.ExplicitBounds.E.EffectivePointModelRequirements
import P.ExplicitBounds.O.OrderedProjectiveEstimateStages

section

namespace ArithBounds.ProjectiveEstimates.WittBounds
open ProjectiveEstimates.OrderedLevels

def QuotientHeightAfterForwardStep : Prop := holdsAfterForwardStep ArithmeticCore.V.Vojta.QuotientHeightBound

def RootHeightAfterForwardStep : Prop := holdsAfterForwardStep ArithmeticCore.V.Vojta.Derivative2.RootHeightBound

def KernelBoundAfterForwardStep : Prop := holdsAfterForwardStep BoundedPolynomialKernel

def InverseBoundAfterForwardStep : Prop := holdsAfterForwardStep BoundedInverseAtRoot

end ArithBounds.ProjectiveEstimates.WittBounds

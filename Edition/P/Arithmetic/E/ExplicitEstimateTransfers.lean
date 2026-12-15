/- Reading edition
Defines propositions asserting that each abstract arithmetic height estimate implies its
explicit counterpart with concrete constants.
-/

import P.Arithmetic.M.MultipointVanishingStatement
import P.NumberFields.A.AuxiliaryRelationReductionInterfaces

noncomputable section
namespace ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates
open ArithmeticCore.NumberFields.PeriodBounds

def TorsionConstructionExplicit : Prop := IntegralApproximationOfRemainder → ExplicitInequalities2.IntegralApproximationOfRemainder

def ProductChainReduction : Prop := wittVanishingOfInputs → ExplicitInequalities2.productChainToMultipointVanishing

def ResidueAdjustmentReduction : Prop := residueToUnitAdjustment → ExplicitInequalities2.residueToUnitAdjustment

end ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates

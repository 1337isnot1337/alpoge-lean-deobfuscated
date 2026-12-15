/- Reading edition
Defines the implication from truncated Teichmüller expansions to word approximations of
Witt vectors whose zeroth coordinate vanishes.
-/

import P.NumberFields.T.TruncatedTeichmullerExpansionPart2
import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

def TeichmullerDigitsGiveWords : Prop := teichmullerExpansionModPow → TeichmullerWordApprox

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

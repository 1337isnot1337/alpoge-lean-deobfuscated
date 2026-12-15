/- Reading edition
Defines the implication from truncated Teichmüller expansions to word approximations of
Witt vectors whose zeroth coordinate vanishes.
-/

import P.NumberFields.T.TruncatedTeichmullerExpansion
import P.NumberFields.W.WittOrbitLineExtensionConditions

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

def TeichmullerDigitsGiveWords : Prop := teichmullerExpansionModPow → TeichmullerWordApprox

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

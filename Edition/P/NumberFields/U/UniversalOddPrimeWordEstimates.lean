/- Reading edition
Packages word congruence approximation and word Cauchy estimates as separate propositions
quantified over all odd prime torus orbit systems.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

def TeichmullerWordCongruence : Prop := ForAllOddPrimeTorusOrbits fun X => WordCongruenceApproximation X

def OddPrimeOrbitWordCauchyEstimate : Prop := ForAllOddPrimeTorusOrbits fun X => WordCauchyEstimate X

end ArithmeticCore.NumberFields.AuxiliaryEstimates

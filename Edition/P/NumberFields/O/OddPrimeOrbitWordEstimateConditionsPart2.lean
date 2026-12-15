/- Reading edition
Defines universal word congruence approximation and Cauchy estimate conditions for torus
orbits over residue fields of odd prime characteristic.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

def TeichmullerWordCongruence : Prop := ForAllOddPrimeTorusOrbits fun X => WordCongruenceApproximation X

def OddPrimeOrbitWordCauchyEstimate : Prop := ForAllOddPrimeTorusOrbits fun X => WordCauchyEstimate X

end ArithmeticCore.NumberFields.AuxiliaryEstimates

import RationalAbc.WeightedPoint
import P.M46214

/-!
# Checking the standalone proof of P.M03901 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.WeightedPoint supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M56484 · lines 82–101 · adapted
-- Compare the defining recursors at arbitrary depth, including a variable stage count.
set_option smartUnfolding false in
theorem nullFiltration_eq : @w439130.null = @WeightedPoint.nullFiltration := rfl

set_option smartUnfolding false in
theorem primeSelection_eq :
    @w439130.v285448 = @PrimeSelection WeightedPoint.terminalVanishing := rfl

-- Project 11 · P.M03901 · lines 85–92 · adapted
-- Keep the two arithmetic premises and the membership premise at the original type.
theorem radical_bound_of_membership : w403962.w233010.w854193.w001040 :=
  WeightedPoint.radical_bound_of_membership

end RationalAbcReading.Original

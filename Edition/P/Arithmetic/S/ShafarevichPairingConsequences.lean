/- Reading edition
Applies the two established arithmetic inputs to obtain nonsurjectivity, conditional
sparsity, pairing uniqueness and the exclusion of integer pairing.
-/

import P.Arithmetic.S.ShafarevichPairingReduction
import P.Arithmetic.S.ShafarevichInputSpecialization

namespace ArithmeticCore.Deduction2.BinaryValues2

theorem importedNotOntoNatTheorem : NotOntoNat2 := (effective_height_results base_scale_input auxiliary_arithmetic_input).1

theorem fewValuesProof : sourceFewIfBelow := (effective_height_results base_scale_input auxiliary_arithmetic_input).2.1

theorem importedPairingUniquenessTheorem : PairingUnique2 := (effective_height_results base_scale_input auxiliary_arithmetic_input).2.2.1

theorem importedNoIntPairingTheorem : NoIntPairing2 := (effective_height_results base_scale_input auxiliary_arithmetic_input).2.2.2

end ArithmeticCore.Deduction2.BinaryValues2

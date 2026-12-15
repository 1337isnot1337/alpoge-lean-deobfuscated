/- Reading edition
Records that pointwise powers, sums and products of computable natural number functions
are again computable, using primitive recursive arithmetic.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.P.PrimitiveRecursiveBinaryPower

namespace AbelianVarietyArithmetic.ComputableNatArith

open Height NumberField Polynomial Module IntermediateField ArithmeticAuxiliaries

theorem computable_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := primrec_nat_pow.to_comp.comp hf hg

theorem computable_add {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computable_mul {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end AbelianVarietyArithmetic.ComputableNatArith

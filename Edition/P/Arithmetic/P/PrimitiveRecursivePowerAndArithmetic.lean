/- Reading edition
Proves that natural exponentiation is primitive recursive and that computable natural
functions are closed under addition, multiplication, exponentiation, maximum, and
truncated subtraction.
-/

import P.Arithmetic.C.ComputableArithmeticClosure
import P.Arithmetic.C.ComputableNaturalArithmeticPart2

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.HeightElimination

theorem primrec_two_nat_pow : NatPowPrimrec := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_nat_arithmetic : ComputableNatArithmetic := fun _ _ _ _ hf hg =>
  ⟨computable_nat_add hf hg, computable_nat_mul hf hg, computable_nat_pow hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

end ArithmeticCore.E.AdmissibleBounds

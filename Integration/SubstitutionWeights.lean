import RationalAbc.Membership.SubstitutionWeights
import P.M46214

/-!
# Checking the standalone proof of P.M41035 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.Membership.SubstitutionWeights supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M41035 · lines 76–82 · adapted
-- Control both substitutions using the digit weights of their variables.
theorem substitution_weights : w403962.w233010.w854193.w141026 :=
  Membership.substitution_weights

end RationalAbcReading.Original

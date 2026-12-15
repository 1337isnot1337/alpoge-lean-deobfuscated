import RationalAbc.Membership.WeightTransfer
import P.M46214

/-!
# Checking the standalone proof of P.M65465 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.Membership.WeightTransfer supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M65465 · lines 42–43 · adapted
-- The two base coordinates preserve weights and the homogeneous lift.
theorem weight_transfer : w403962.w233010.w854193.w909268 :=
  Membership.weight_transfer

end RationalAbcReading.Original

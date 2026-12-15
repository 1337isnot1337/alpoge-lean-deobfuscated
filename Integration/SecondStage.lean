import RationalAbc.Membership.SecondStage
import P.M46214

/-!
# Checking the standalone proof of P.M34862 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.Membership.SecondStage supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M34862 · lines 32–108 · adapted
-- Use first-stage membership and the two decompositions of the terminal polynomial.
theorem second_stage_membership : w403962.w233010.w854193.w257367 :=
  Membership.second_stage_membership

end RationalAbcReading.Original

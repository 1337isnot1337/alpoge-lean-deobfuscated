import RationalAbc.Membership.FirstStage
import P.M46214

/-!
# Checking the standalone proof of P.M10113 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.Membership.FirstStage supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M10113 · lines 33–74 · adapted
-- Apply weight transfer and the factor argument to each certificate-space polynomial.
theorem first_stage_membership : w403962.w233010.w854193.w167634 :=
  Membership.first_stage_membership

end RationalAbcReading.Original

import RationalAbc.Membership.FactorMembership
import P.M46214

/-!
# Checking the standalone proof of P.M12917 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.Membership.FactorMembership supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M12917 · lines 62–148 · adapted
-- Each Taylor term belongs to the required product of submodules.
theorem factor_membership : w403962.w233010.w854193.w650546 :=
  Membership.factor_membership

end RationalAbcReading.Original

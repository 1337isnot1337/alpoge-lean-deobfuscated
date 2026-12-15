import RationalAbc.Membership.CoordinateSubstitution
import P.M46214

/-!
# Checking the standalone proof of P.M77618 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.Membership.CoordinateSubstitution supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M77618 · lines 39–90 · adapted
-- Isolate one factor and check the relation in the remaining coordinates.
theorem coordinate_substitution : w403962.w233010.w854193.w596553 :=
  Membership.coordinate_substitution

end RationalAbcReading.Original

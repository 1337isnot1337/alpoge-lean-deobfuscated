/- Reading edition
The quotient is expressed by a product identity on the half-plane Re(s) > 1. The original
proof tries both field orders and both orientations of that identity.
-/

import Statements.DedekindConjecture
import P.Zeta.D.DedekindConjectureResults

set_option autoImplicit false

namespace DedekindQuotientProof

theorem published_result : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.zeta_quotient_entire k K
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ZetaTheory.DedekindResults.zeta_quotient_entire K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ZetaTheory.DedekindResults.zeta_quotient_entire

end DedekindQuotientProof

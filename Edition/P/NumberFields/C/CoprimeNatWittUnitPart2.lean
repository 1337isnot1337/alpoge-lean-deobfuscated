/- Reading edition
Proves that a natural number coprime to the prime p is a unit in p-typical Witt vectors,
by checking its zeroth coefficient is nonzero.
-/

import P.NumberFields.W.WittNullSpaceDescentStatementPart2

namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory

theorem coprime_nat_is_witt_unit : CoprimeNatIsWittUnit := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end ArithmeticCore.NumberFields.PositivelyHomogeneous

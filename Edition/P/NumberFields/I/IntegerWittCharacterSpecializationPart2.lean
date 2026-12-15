/- Reading edition
Shows that the Witt character polynomial specializes to the integer character polynomial
at integer Witt points because Frobenius fixes integer casts.
-/

import P.NumberFields.W.WittCharacterDualityCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace IntegerCharacterSpecialization

theorem iterate_frobenius_int_cast (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    iterateWittFrobenius p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end IntegerCharacterSpecialization

theorem integer_character_specialization : IntegerCharacterSpecialization := by
  intro p _ ι _ _ dep c K _ z
  unfold wittCharacterProduct integerCharacterPolynomial
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [integerWittPoint, IntegerCharacterSpecialization.iterate_frobenius_int_cast, map_intCast]

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality

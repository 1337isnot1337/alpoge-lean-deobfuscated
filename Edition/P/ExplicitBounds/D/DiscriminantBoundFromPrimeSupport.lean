/- Reading edition
Bounds the absolute discriminant of a number field by a power of m, with exponent the
squared degree plus one, when every prime dividing the discriminant divides m.
-/

import P.ExplicitBounds.D.DiscriminantStatementDefinitions

section

noncomputable section
open NumberField Module

namespace ArithBounds.FieldCounting.DiscriminantTools.DerivationIntegrality
open CountingFields2

theorem nat_abs_discr_le_pow_of_prime_dvd (dvd : discrDvdPow) (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

end ArithBounds.FieldCounting.DiscriminantTools.DerivationIntegrality

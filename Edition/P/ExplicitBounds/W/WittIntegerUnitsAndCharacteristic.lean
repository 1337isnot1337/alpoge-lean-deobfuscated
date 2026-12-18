/- Reading edition
Over a field K of prime characteristic p, shows integers indivisible by p are units
in WittVector p K and deduces characteristic zero by factoring out powers of p.
-/

import Mathlib

section

namespace ArithBounds.WittRootLifting

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem isUnit_intCast_of_not_dvd (n : ℤ) (h : ¬ (p : ℤ) ∣ n) : IsUnit (n : WittVector p K) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_intCast]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff K p n).1 h0)

theorem wittVector_charZero : CharZero (WittVector p K) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Fact.out : p.Prime).ne_one
  have hMUnit : IsUnit (m : WittVector p K) :=
    mod_cast isUnit_intCast_of_not_dvd p K m (mod_cast hm)
  push_cast at hn
  rw [hMUnit.mul_left_eq_zero] at hn
  exact WittVector.p_nonzero p K (pow_eq_zero_iff'.1 hn).1

end ArithBounds.WittRootLifting

/- Reading edition
Shows a prime dividing ±Aᴺ divides A, and deduces that the vector of signed N-th powers
has gcd one whenever the four bases share no common divisor.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace PrimitiveQuadrupleGcdOne

theorem prime_dvd_signed_pow_base {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end PrimitiveQuadrupleGcdOne

open PrimitiveQuadrupleGcdOne in
theorem primitive_quadruple_gcd_one_proof : PrimitiveQuadrupleGcdOne := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with hWitness
  set g := Finset.univ.gcd v with hg
  have hTermNonneg3 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have hNotDvdDeriv : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => hNotDvdDeriv.trans (hdvd i)
    exact hcop p (prime_dvd_signed_pow_base hp (Or.inl rfl) (key 0)) (prime_dvd_signed_pow_base hp (Or.inl rfl) (key 1))
      (prime_dvd_signed_pow_base hp (Or.inr rfl) (key 2)) (prime_dvd_signed_pow_base hp (Or.inr rfl) (key 3))
  omega

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

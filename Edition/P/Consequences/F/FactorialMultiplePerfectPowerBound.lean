/- Reading edition
P.M04098 · When can c · n! be a perfect power?

If c is a nonzero integer and c · n! = z^d with d ≥ 2, then n < 2|c|. For example
6 · 3! = 6², and 3 < 12.

Suppose n ≥ 2|c|. Bertrand's postulate applied to ⌊n/2⌋ gives a prime p with
⌊n/2⌋ < p ≤ 2⌊n/2⌋ (source lines 23–26). So p ≤ n, n < 2p and p > |c|.

On one side p divides n!, hence z^d and z, so p² divides z^d = c · n!. Since p > |c| ≥ 1, the
prime p does not divide c, and p² divides n! (lines 27–36). On the other side n < 2p leaves
p itself as the only multiple of p up to n, so p divides n! exactly once (lines 10–19). For
n = 10 the prime is p = 7.

The assumption d ≥ 2 is used to get p² from p ∣ z. P.M62777 needs this result when the
remainder R(z) is 0, because the abc inequality requires three nonzero terms.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace ArithmeticResults

private theorem prime_sq_not_dvd_factorial {p n : ℕ} (hp : p.Prime) (hn : n < 2 * p) :
    ¬ p ^ 2 ∣ n.factorial := by
  have := Fact.mk hp
  have hLogLt : Nat.log p n < 2 :=
    Nat.log_lt_of_lt_pow' two_ne_zero (hn.trans_le (by nlinarith [hp.two_le]))
  have hPadicVal : padicValNat p n.factorial = n / p := by
    simp [padicValNat_factorial hLogLt]
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero n), hPadicVal]
  have : n / p < 2 := Nat.div_lt_of_lt_mul (by linarith)
  omega

theorem factorial_power_lt_twice_nat_abs : FactorialPowerIndexBound := by
  intro c z d n hd hc h
  by_contra! hle
  have hc1 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  obtain ⟨p, hp, hlt, hPLe⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpc : ¬ (p : ℤ) ∣ c := fun hdvd => by
    have := Nat.le_of_dvd hc1 (Int.ofNat_dvd_left.mp hdvd)
    omega
  have hPDvdZ : (p : ℤ) ∣ z := hpz.dvd_of_dvd_pow (n := d) <| h ▸
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpn)) c
  have hsq : (p : ℤ) ^ 2 ∣ c * n.factorial :=
    h ▸ (pow_dvd_pow_of_dvd hPDvdZ 2).trans (pow_dvd_pow z hd)
  have hSqDvd := hpz.pow_dvd_of_dvd_mul_left 2 hpc hsq
  exact prime_sq_not_dvd_factorial (n := n) hp (by omega) (by exact_mod_cast hSqDvd)

end ArithmeticResults

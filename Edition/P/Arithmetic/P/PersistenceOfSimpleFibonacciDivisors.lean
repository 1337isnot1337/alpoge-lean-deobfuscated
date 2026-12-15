/- Reading edition
Combines the multiple-index Fibonacci congruence with coprimality of consecutive Fibonacci
numbers to preserve prime multiplicity one under index multiplication by a coprime factor.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

private theorem prime_sq_dvd_fib_congruence_rhs {p n k : ℕ} (hpn : p ∣ Nat.fib n)
    (hc : (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2])
    (hDvdFib : p ^ 2 ∣ Nat.fib (n * k)) :
    p ^ 2 ∣ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) := by
  have d1 : (p : ℤ) ^ 2 ∣ (Nat.fib n : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.2 hpn) 2
  have d2 : (p : ℤ) ^ 2 ∣ (Nat.fib (n * k) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 hDvdFib
  have d3 := dvd_add (dvd_trans d1 hc.dvd) d2
  rw [sub_add_cancel] at d3
  exact_mod_cast d3

private theorem prime_not_dvd_fib_succ_pow {p n j : ℕ} (hp : p.Prime) (hpn : p ∣ Nat.fib n) :
    ¬ p ∣ Nat.fib (n + 1) ^ j := by
  intro h
  have h1 := hp.dvd_of_dvd_pow h
  have hg : p ∣ Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) := Nat.dvd_gcd hpn h1
  rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem fib_simple_persistence_of_congruence : FibCongruenceToSimplePersistence := by
  intro h p n k hp hpn hnk2 hpk hDvdFib
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (dvd_zero p) hpk
    · exact hk
  have d := prime_sq_dvd_fib_congruence_rhs hpn (h n k hk) hDvdFib
  obtain ⟨m, hm⟩ := hpn
  have hPNotDvd : ¬ p ∣ m := by
    rintro ⟨l, rfl⟩
    exact hnk2 ⟨l, by rw [hm]; ring⟩
  rw [hm, show k * (p * m) * Nat.fib (n + 1) ^ (k - 1) = p * (k * m * Nat.fib (n + 1) ^ (k - 1)) by
    ring, pow_two] at d
  have d' := (Nat.mul_dvd_mul_iff_left hp.pos).1 d
  rcases hp.dvd_mul.1 d' with h1 | h1
  · rcases hp.dvd_mul.1 h1 with h2 | h2
    · exact hpk h2
    · exact hPNotDvd h2
  · exact prime_not_dvd_fib_succ_pow hp ⟨m, hm⟩ h1

end ArithmeticCore.ExplicitTowerInstances

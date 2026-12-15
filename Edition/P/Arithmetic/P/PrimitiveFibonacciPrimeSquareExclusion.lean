/- Reading edition
Combines Fibonacci divisibility and lifting hypotheses to exclude p² from the Fibonacci
number at the prescribed index p ± 1 for eligible primitive prime divisors.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

private theorem fib_test_index_pos_and_not_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    0 < fibPrimeIndex p ∧ ¬ p ∣ fibPrimeIndex p := by
  have h3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · have := hp.two_le
      rcases h with ⟨m, rfl⟩
      omega
  unfold fibPrimeIndex
  split_ifs
  · refine ⟨by omega, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine ⟨by omega, fun h => ?_⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem primitive_fib_prime_sq_not_dvd : PrimitiveToAdjustedFibNondivisibility := by
  intro hdvd hlift p n h2 h5 ⟨hp, hpn, hsq, hprim⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp) hsq
    · exact h
  obtain ⟨hAbsNormPos4, hpI⟩ := fib_test_index_pos_and_not_dvd hp h2
  have hpg : p ∣ Nat.fib (Nat.gcd n (fibPrimeIndex p)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpn (hdvd p hp h2 h5)
  have hg : Nat.gcd n (fibPrimeIndex p) = n := by
    have hle := Nat.gcd_le_left (fibPrimeIndex p) hn
    have hpos := Nat.gcd_pos_of_pos_right n hAbsNormPos4
    by_contra hNonzero
    exact hprim _ hpos (lt_of_le_of_ne hle hNonzero) hpg
  obtain ⟨k, hk⟩ : n ∣ fibPrimeIndex p := Nat.gcd_eq_left_iff_dvd.mp hg
  have hpk : ¬ p ∣ k := fun h => hpI (hk ▸ dvd_mul_of_dvd_right h n)
  rw [hk]
  exact hlift p n k hp hpn hsq hpk

end ArithmeticCore.ExplicitTowerInstances

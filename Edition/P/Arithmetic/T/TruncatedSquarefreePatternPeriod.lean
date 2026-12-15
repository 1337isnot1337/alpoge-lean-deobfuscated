/- Reading edition
Shows that adding the square of z factorial preserves avoidance of prime squares up to z
and hence preserves the corresponding shifted pattern.
-/

module
public import P.Arithmetic.S.SquarefreeGapDensityCauchyEstimates

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

private theorem small_prime_sq_free_add_factorial_sq (z n : ℕ) :
    avoidsSmallPrimeSquares z (n + z.factorial ^ 2) ↔ avoidsSmallPrimeSquares z n := by
  unfold avoidsSmallPrimeSquares
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem truncated_pattern_factorial_sq_period : SieveGapPredicatePeriodic := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [isSievedGap, e, small_prime_sq_free_add_factorial_sq]

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

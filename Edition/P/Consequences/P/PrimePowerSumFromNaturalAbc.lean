/- Reading edition
P.M24309 · A prime power in one summand counts only once in abc

Let v and w be positive and coprime, and let pᵗ divide w for a prime p. Assume the natural
abc inequality for one pair ε > 0, K. The theorem gives
v + w ≤ K (rad(v(v + w)) · p · w/pᵗ)^(1 + ε).

Write w = pᵗm (source line 22). The abc inequality for v + w has rad(v · w · (v + w)) on the
right (line 24). Splitting off w costs a factor rad w (lines 25–30), and rad w is at most
rad(pᵗ) · rad m ≤ p · m (lines 10–18). So the factor pᵗ of w is replaced by p. The cofactor
m = w/pᵗ is bounded by itself, since nothing is known about its primes. The case t = 0 is
separate: then rad(pᵗ) = 1 ≤ p (lines 14–16).

For v = 1 and w = 2ᵗ with t ≥ 1 we have m = 1, and the bound reads
1 + 2ᵗ ≤ K (2 · rad(1 + 2ᵗ))^(1 + ε).

To put the larger base into the right-hand side one needs K ≥ 0. This is not assumed. It
follows because v + w is positive and at most K times a nonnegative power (lines 35–40).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem radical_prime_pow_mul_le (hR : NaturalRadicalProperties) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : abcRadical (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, hRadProp, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [hRadProp p t ht]
    exact hle p hp.pos

theorem prime_power_sum_bound_of_natural_abc : PrimePowerSumBoundOfNaturalAbc := by
  intro hR ε K hε hK v w t p hvPos hw hvw hp hpDvd
  obtain ⟨m, rfl⟩ := hpDvd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) hvPos hw hvw rfl
  have hRadMul : abcRadical (v * (p ^ t * m) * (v + p ^ t * m)) ≤ abcRadical (v * (v + p ^ t * m)) * (p * m) :=
    calc abcRadical (v * (p ^ t * m) * (v + p ^ t * m))
        = abcRadical (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ abcRadical (v * (v + p ^ t * m)) * abcRadical (p ^ t * m) := hR.1 _ _
      _ ≤ abcRadical (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (radical_prime_pow_mul_le hR hp hm)
  have hpPowNe : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hDivEq : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (abcRadical (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [hDivEq]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 hRadMul).trans_eq (by push_cast; ring)

end ArithmeticResults

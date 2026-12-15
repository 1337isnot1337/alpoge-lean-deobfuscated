/- Reading edition
Bounds the radical of pᵗ·m by p·m using standard radical properties, then derives a prime
power sum bound from a natural number abc type hypothesis.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem radical_prime_pow_mul_le (hR : NaturalRadicalProperties) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : abcRadical (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, hPowBound8, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [hPowBound8 p t ht]
    exact hle p hp.pos

theorem prime_power_sum_bound_of_natural_abc : PrimePowerSumBoundOfNaturalAbc := by
  intro hR ε K hε hK v w t p hWitness hw hvw hp hAux3
  obtain ⟨m, rfl⟩ := hAux3
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) hWitness hw hvw rfl
  have hMemRadical : abcRadical (v * (p ^ t * m) * (v + p ^ t * m)) ≤ abcRadical (v * (v + p ^ t * m)) * (p * m) :=
    calc abcRadical (v * (p ^ t * m) * (v + p ^ t * m))
        = abcRadical (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ abcRadical (v * (v + p ^ t * m)) * abcRadical (p ^ t * m) := hR.1 _ _
      _ ≤ abcRadical (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (radical_prime_pow_mul_le hR hp hm)
  have hPoint4 : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hDivEq2 : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (abcRadical (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [hDivEq2]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 hMemRadical).trans_eq (by push_cast; ring)

end ArithmeticResults

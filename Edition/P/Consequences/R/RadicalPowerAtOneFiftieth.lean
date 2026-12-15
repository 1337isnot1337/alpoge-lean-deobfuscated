/- Reading edition
Specializes a parameterized estimate at index one and uses positivity of the weighted
radical and the cubic-square size to obtain the radical power bound at ε = 1/50.
-/

module

public import P.Consequences.P.PrimitiveCubeSquareRadicalImplication

@[expose] public section

namespace ArithmeticResults

private lemma weightedRadical_pos (x k : ℤ) : 0 < weightedRadical x k := by
  unfold weightedRadical
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma one_le_cubic_square_size (x y : ℤ) (h : x ^ 3 ≠ y ^ 2) :
    (1 : ℝ) ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.2 h)
  have : (1 : ℤ) ≤ max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := le_max_of_le_right hk
  exact_mod_cast this

theorem radical_power_at_one_fiftieth : PrimitiveRadicalBoundOfCubeSquareAbc := by
  intro C hC x y hNonzero hReductionBound
  have h := hC 1 x y hNonzero hReductionBound
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  set Q : ℝ := (weightedRadical x (x ^ 3 - y ^ 2) : ℝ) with hQDef
  have hM1 : 1 ≤ M := one_le_cubic_square_size x y hNonzero
  have hQLower : 1 ≤ Q := by
    have h0 : 1 ≤ weightedRadical x (x ^ 3 - y ^ 2) := weightedRadical_pos _ _
    rw [hQDef]
    exact_mod_cast h0
  have hQNonneg : 0 ≤ Q := by linarith
  have he : (6 + 1 / (((1 : ℕ) : ℝ) + 1)) = (13 / 2 : ℝ) := by norm_num
  rw [he] at h
  have hOneLe2 : (1 : ℝ) ≤ (C 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos (C 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h
      linarith
    · exact_mod_cast hpos
  have hCNonneg : (0 : ℝ) ≤ (C 1 : ℝ) := by linarith
  have he1 : ((1 : ℝ) - 5 * (1 / 50)) / 6 = 3 / 20 := by norm_num
  have hESq : (1 : ℝ) + 1 / 50 = 51 / 50 := by norm_num
  rw [he1, hESq]
  have hQp : (0 : ℝ) ≤ Q ^ (13 / 2 : ℝ) := Real.rpow_nonneg hQNonneg _
  calc M ^ (3 / 20 : ℝ) ≤ ((C 1 : ℝ) * Q ^ (13 / 2 : ℝ)) ^ (3 / 20 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = (C 1 : ℝ) ^ (3 / 20 : ℝ) * Q ^ (39 / 40 : ℝ) := by
        rw [Real.mul_rpow hCNonneg hQp, ← Real.rpow_mul hQNonneg]
        norm_num
    _ ≤ (C 1 : ℝ) * Q ^ (51 / 50 : ℝ) := by
        apply mul_le_mul
        · calc (C 1 : ℝ) ^ (3 / 20 : ℝ) ≤ (C 1 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hOneLe2 (by norm_num)
            _ = (C 1 : ℝ) := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_le hQLower (by norm_num)
        · exact Real.rpow_nonneg hQNonneg _
        · exact hCNonneg

end ArithmeticResults

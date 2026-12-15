/- Reading edition
P.M96538 · How large can a + b be when a, b and a + b have only small prime factors?

Let a and b be coprime positive integers, and suppose every prime dividing ab(a + b) is at most
y. Assume the abc inequality for coprime positive integers with some ε > 0 and constant K. The
result is a + b ≤ K · 4^(y(1 + ε)).

The proof applies abc to a and b themselves (source line 14). By P.M30532 the radical of
ab(a + b) is at most 4ʸ, however large a and b are (lines 12–13). This can be inserted into the
abc inequality because K ≥ 0: the positive number a + b is at most K times a nonnegative number
(lines 15–24).

For 3 + 125 = 128 the primes are 2, 3 and 5, so y = 5. The radical is 30, and 4⁵ = 1024.
P.M69002 writes the bound as exp(Cy).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

theorem smooth_sum_bound_of_natural_abc : SmoothSumBoundOfNaturalAbc := by
  intro hprim ε K _ hK a b y ha hb hab hy
  have hRadLe : (abcRadical (a * b * (a + b)) : ℝ) ≤ (4 : ℝ) ^ y := by
    exact_mod_cast hprim _ y (by positivity) hy
  have hc := hK a b (a + b) ha hb hab rfl
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * (abcRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
    linarith
  calc ((a + b : ℕ) : ℝ) ≤ K * (abcRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) := hc
    _ ≤ K * ((4 : ℝ) ^ y) ^ (1 + ε) := by gcongr
    _ = K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end ArithmeticResults

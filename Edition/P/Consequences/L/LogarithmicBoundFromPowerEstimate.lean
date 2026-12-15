/- Reading edition
P.M69002 · From a + b ≤ K · 4^(y(1 + ε)) to a + b ≤ exp(Cy)

The hypothesis is the bound a + b ≤ K · 4^(y(1 + ε)) of P.M96538 for one ε > 0 and one K. It
holds for coprime positive integers a, b whenever every prime dividing ab(a + b) is at most y.
The result replaces it by a + b ≤ exp(Cy), with
  C = log(max(K, 1)) + (1 + ε) log 4,
which does not depend on a, b or y (source line 12).

Since 4^(y(1 + ε)) = exp((1 + ε) y log 4), only the factor K has to be moved into the exponent.
Replacing K by max(K, 1) makes its logarithm nonnegative (lines 17 and 19). Also y ≥ 1,
because a + b ≥ 2 has a prime factor and that prime is at most y (lines 13–16).
Hence log(max(K, 1)) ≤ y log(max(K, 1)), and the whole exponent is at most Cy (lines 20–25).

For coprime positive a and b, let y be the largest prime dividing ab(a + b). Taking
logarithms gives log(a + b) ≤ Cy, so this prime is at least log(a + b)/C. Here C > 0 because
ε > 0.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open Real

theorem log_bound_of_power_estimate : SmoothCoprimeSumOfInequality := by
  rintro ⟨ε, K, -, hK⟩
  refine ⟨log (max K 1) + (1 + ε) * log 4, fun a b y ha hb hab hy => ?_⟩
  have hp := Nat.minFac_prime (n := a + b) (by omega)
  have hy1 : (1 : ℝ) ≤ y := by
    have := hy _ hp (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
    exact_mod_cast hp.one_lt.le.trans this
  have hLogNonneg : 0 ≤ log (max K 1) := log_nonneg (le_max_right _ _)
  calc ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := hK a b y ha hb hab hy
    _ ≤ max K 1 * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by gcongr; exact le_max_left _ _
    _ = exp (log (max K 1) + (1 + ε) * log 4 * y) := by
      rw [exp_add, exp_log (by positivity), rpow_def_of_pos (by norm_num)]
      ring_nf
    _ ≤ exp ((log (max K 1) + (1 + ε) * log 4) * y) := by
      gcongr
      nlinarith

end ArithmeticResults

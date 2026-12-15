/- Reading edition
Differentiates a prime Dirichlet series with bounded coefficients on Re w > 1, introducing
a factor of −log p in each term.
-/

module

public import P.ZeroEstimates.P.PrimeSupportedDirichletSeries

@[expose] public section

namespace ZeroEstimates.FieldBounds

theorem has_deriv_at_prime_dirichlet_series {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (primeRestriction a) := by
    funext z
    exact prime_tsum_eq_lSeries a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (primeRestriction fun n => a n * (Real.log n : ℂ)) w :=
    prime_tsum_eq_lSeries (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (primeRestriction a) = primeRestriction fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, primeRestriction]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (primeRestriction a) < w.re :=
    (prime_abscissa_of_abs_conv_le_one hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end ZeroEstimates.FieldBounds

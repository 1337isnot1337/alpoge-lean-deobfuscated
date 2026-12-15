/- Reading edition
Uses a scaling decomposition and positivity of the conductor product to transfer a
primitive pair estimate to the specified tail bound.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting Real

private theorem large_prime_conductor_pos (A B : ℤ) : 0 < conductorAwayFromTwoThree A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem tail_bound_of_primitive_reduction : TailWeightFromPrimitiveReduction := by
  intro hReductionBound hBoundAux f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, hdStep, -, hcard⟩ := hReductionBound f X Y hX hY A B htail
  set N := conductorAwayFromTwoThree A' B'
  have hN := large_prime_conductor_pos A' B'
  have hDNLeX : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := hdStep
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ primeFactorPowerConstant n * X ^ (1 / ((n : ℝ) + 1)) :=
    (hBoundAux n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (conductorAwayFromTwoThree A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (primeFactorPowerConstant n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (primeFactorPowerConstant n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end ArithmeticResults.ConductorCount2

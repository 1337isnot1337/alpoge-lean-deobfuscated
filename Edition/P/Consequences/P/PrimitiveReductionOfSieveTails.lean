/- Reading edition
Combines primitive scaling and sieve support bounds to control the conductor factor,
discriminant quotient, and number of prime factors for pairs contributing beyond the
cutoff.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem disc_polynomial_scale (d : ℤ) (A B : ℤ) :
    discriminantForm (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * discriminantForm A B := by
  unfold discriminantForm; ring

private theorem prime_support_of_exponent_ne_zero {p : ℕ} {A B : ℤ} (h : largePrimeConductorExponent p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ discriminantForm A B := by
  unfold largePrimeConductorExponent at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem exponent_ne_zero_of_dvd_disc {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ discriminantForm A B) : largePrimeConductorExponent p A B ≠ 0 := by
  unfold largePrimeConductorExponent
  split_ifs <;> omega

private theorem card_prime_factors_scaled_le (hI : DiscriminantFactorizationIdentities) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : discriminantForm A' B' ≠ 0) :
    (conductorAwayFromTwoThree ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * conductorAwayFromTwoThree A' B').primeFactors.card := by
  have hDAux : discriminantForm ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [disc_polynomial_scale]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : conductorAwayFromTwoThree A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : largePrimeConductorExponent p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ hDAux).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := prime_support_of_exponent_ne_zero hfac
  rw [disc_polynomial_scale] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact exponent_ne_zero_of_dvd_disc h5 h

theorem tail_reduction_from_scaled_support : TailReductionFromScaledSupport := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, hYPow, hSign, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, hReductionBound⟩ := hS A B hD
  have hD' : discriminantForm A' B' ≠ 0 := by
    rw [disc_polynomial_scale] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt hYPow).le
  obtain ⟨hdvd, hScale9⟩ := hT f d A' B' hd hReductionBound hD' n hn hSign
  obtain ⟨hAbsNormNeZero, -⟩ := hI A' B' hD'
  set N := conductorAwayFromTwoThree A' B'
  set J := discriminantToLargeConductorRatio A' B'
  have hIndexJ : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← hAbsNormNeZero, h, mul_zero]
  have habs : ((|discriminantForm ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [disc_polynomial_scale, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← hAbsNormNeZero]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, hReductionBound, hD', ?_, ?_, card_prime_factors_scaled_le hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right hScale9 (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast hIndexJ)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := hYPow
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end ArithmeticResults.ConductorCount2

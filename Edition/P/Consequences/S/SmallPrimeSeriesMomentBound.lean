/- Reading edition
Uses coefficient decay at two and three to establish positive local series sums and bound
weighted absolute partial sums by p¹⁷.
-/

module

public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open Real

private theorem average_coefficient_one (f : ℕ → ℤ → ℤ → ℕ) : weightedResidueAverage f 1 = 1 := by
  simp [weightedResidueAverage, residuePairAverage, signedWeight, discriminantScale2]

private theorem neg_five_over_thirty_six_pow_bound {x : ℝ} (hx : 2 ≤ x) : x ^ (-(5 : ℝ) / 36) ≤ 23 / 25 := by
  have hx0 : 0 < x := by linarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 36 ≠ 0)).1 ?_
  rw [← rpow_mul_natCast hx0.le]
  norm_num
  exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 5)).trans (by norm_num)

theorem small_prime_series_of_coefficients : SmallPrimeFactorFromCoefficients := by
  intro hc f p hp
  obtain ⟨hc1, hk, hb, h0⟩ := hc f p hp
  have hp2 : (2 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hsum : Summable (smallPrimeValuationTerm f p) := by
    refine .of_nonneg_of_le (fun k ↦ (hb k).1) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num : -(1 : ℝ) / 6 < 0))).mul_left
        ((p : ℝ) ^ 12))
    rw [← rpow_mul_natCast hp0.le]
    convert (hb k).2 using 3
    ring
  refine ⟨?_, hsum.tsum_pos (fun k ↦ (hb k).1) 0 h0, fun E ↦ ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simpa [Finset.sum_range_succ, average_coefficient_one, hc1, hk, smallPrimeEulerFactor] using hsum.hasSum
  set r : ℝ := (p : ℝ) ^ (-(5 : ℝ) / 36) with hr
  have hRpowScale (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = p ^ ((e : ℝ) / 36) := by
    rw [← rpow_natCast, ← rpow_mul hp0.le]
    ring_nf
  have hPowMulR (e : ℕ) : (p : ℝ) ^ 13 * r ^ e = p ^ (13 - 5 * (e : ℝ) / 36) := by
    rw [hr, ← rpow_mul_natCast hp0.le, ← rpow_natCast, ← rpow_add hp0]
    ring_nf
  have hTermBound24 (e : ℕ) :
      |weightedResidueAverage f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤ p ^ 13 * r ^ e := by
    rw [hRpowScale, hPowMulR]
    match e with
    | 0 =>
      rw [pow_zero, average_coefficient_one, abs_one, one_mul]
      exact rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    | 1 =>
      rw [pow_one, hc1, abs_neg, abs_one, one_mul]
      exact rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    | k + 2 =>
      rw [hk, abs_of_nonneg (hb k).1]
      calc smallPrimeValuationTerm f p k * (p : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 36)
          ≤ p ^ 12 * p ^ (-(k : ℝ) / 6) * p ^ (((k + 2 : ℕ) : ℝ) / 36) := by
            gcongr
            exact (hb k).2
        _ = p ^ (12 + -(k : ℝ) / 6 + ((k + 2 : ℕ) : ℝ) / 36) := by
            rw [rpow_add hp0, rpow_add hp0, rpow_ofNat]
        _ ≤ p ^ (13 - 5 * ((k + 2 : ℕ) : ℝ) / 36) :=
            rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith)
  calc ∑ e ∈ Finset.range E, |weightedResidueAverage f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36)
      ≤ ∑ e ∈ Finset.range E, (p : ℝ) ^ 13 * r ^ e := Finset.sum_le_sum fun e _ ↦ hTermBound24 e
    _ = p ^ 13 * ∑ e ∈ Finset.Ico 0 E, r ^ e := by rw [← Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ p ^ 13 * (r ^ 0 / (1 - r)) := by
      gcongr
      exact geom_sum_Ico_le_of_lt_one (by positivity) (by linarith [neg_five_over_thirty_six_pow_bound hp2])
    _ ≤ p ^ 13 * (25 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [pow_zero, div_le_iff₀ (by linarith [neg_five_over_thirty_six_pow_bound hp2])]
      linarith [neg_five_over_thirty_six_pow_bound hp2]
    _ ≤ p ^ 17 := by rcases hp with rfl | rfl <;> norm_num

end ArithmeticResults.ConductorCount2

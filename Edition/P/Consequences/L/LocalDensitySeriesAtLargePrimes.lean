/- Reading edition
Rewrites the local density weights at primes p ≥ 5 in the variable p^(−1/6), bounds each
weight by 3/p^(k+1), and evaluates the weighted series sum.
-/

module

public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open Real

private theorem rpow_ratio_eq_pow_neg_sixth {q : ℝ} (hq : 0 < q) {k m n : ℕ}
    (h : n + 5 * k = 6 * m) : (q ^ k) ^ ((5 : ℝ) / 6) / q ^ m = (q ^ (-(1 : ℝ) / 6)) ^ n := by
  have hy : (q ^ ((1 : ℝ) / 6)) ^ 6 = q := by
    rw [← rpow_natCast, ← rpow_mul hq.le]; norm_num
  have hPowEq : (q ^ k) ^ ((5 : ℝ) / 6) = (q ^ ((1 : ℝ) / 6)) ^ (5 * k) := by
    rw [← rpow_natCast q k, ← rpow_mul hq.le, ← rpow_natCast _ (5 * k), ← rpow_mul hq.le]
    congr 1
    push_cast
    ring
  have hy0 : 0 < q ^ ((1 : ℝ) / 6) := rpow_pos_of_pos hq _
  rw [hPowEq, neg_div, rpow_neg hq.le, inv_pow]
  nth_rw 2 [← hy]
  rw [← pow_mul, show 6 * m = 5 * k + n by omega, pow_add]
  field_simp

private theorem local_weight_mul_rpow_eq {p : ℕ} (hp : (0 : ℝ) < p) {x : ℝ}
    (hx : x = (p : ℝ) ^ (-(1 : ℝ) / 6)) (k : ℕ) :
    positiveExcessDensity p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) =
      if k = 0 then 0 else
        (1 - x ^ 6) ^ 2 * x ^ (k + 6) + (if 5 ≤ k then (1 - x ^ 6) ^ 2 * x ^ (k + 6) else 0) +
        (if k = 1 ∨ k = 2 then (1 - x ^ 6) * x ^ (k + 12)
          else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - x ^ 6) * x ^ (k + 6) else 0) := by
  have hInvEq : 1 / (p : ℝ) = x ^ 6 := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp.le]; norm_num [rpow_neg_one]
  have e1 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ (k + 1) = x ^ (k + 6) := by
    rw [hx]; exact rpow_ratio_eq_pow_neg_sixth hp (by omega)
  have e2 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ (k + 2) = x ^ (k + 12) := by
    rw [hx]; exact rpow_ratio_eq_pow_neg_sixth hp (by omega)
  unfold positiveExcessDensity
  rw [hInvEq]
  split_ifs <;> simp only [add_mul, zero_mul, div_mul_eq_mul_div, mul_div_assoc, e1, e2]

private theorem local_weight_bounds {p : ℕ} (hp : (1 : ℝ) ≤ p) (k : ℕ) :
    0 ≤ positiveExcessDensity p k ∧ positiveExcessDensity p k ≤ 3 / (p : ℝ) ^ (k + 1) := by
  have hinv : 0 ≤ 1 / (p : ℝ) := by positivity
  have hu0 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have hu1 : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
  have hP : 0 < (p : ℝ) ^ (k + 1) := by positivity
  have hsq : (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ (k + 1) := by
    gcongr; exact pow_le_one₀ hu0 hu1
  have hTermLe : (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ (k + 1) := by gcongr
  have hGeometricBound2 : (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) ≤ 1 / (p : ℝ) ^ (k + 1) :=
    calc (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) ≤ 1 / (p : ℝ) ^ (k + 2) := by gcongr
      _ ≤ 1 / (p : ℝ) ^ (k + 1) := by gcongr; omega
  have n1 : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) := by positivity
  have hTermNonneg : 0 ≤ (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) := div_nonneg hu0 hP.le
  have hNextNonneg : 0 ≤ (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) := div_nonneg hu0 (by positivity)
  have hThreeNonneg : 0 ≤ 3 / (p : ℝ) ^ (k + 1) := by positivity
  have h3 : 3 / (p : ℝ) ^ (k + 1) = 1 / (p : ℝ) ^ (k + 1) * 3 := by ring
  unfold positiveExcessDensity
  split_ifs <;> constructor <;> linarith

theorem local_weight_series_spec : LargePrimeSeriesEvaluation := by
  intro p hFiveLe
  have hFiveLeReal : (5 : ℝ) ≤ p := by exact_mod_cast hFiveLe
  have hp : (0 : ℝ) < p := by linarith
  set x := (p : ℝ) ^ (-(1 : ℝ) / 6) with hx
  have hx0 : 0 < x := rpow_pos_of_pos hp _
  have hPowSix : x ^ 6 = 1 / (p : ℝ) := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp.le]; norm_num [rpow_neg_one]
  have hSixthPowerLe : x ^ 6 ≤ 1 / 5 := by
    rw [hPowSix]; exact one_div_le_one_div_of_le (by norm_num) hFiveLeReal
  have hx1 : x < 1 := by
    by_contra h
    have := one_le_pow₀ (n := 6) (not_lt.mp h)
    linarith
  have hBound := local_weight_mul_rpow_eq hp hx
  refine ⟨local_weight_bounds (by linarith), ?_, ?_⟩
  · have htail : HasSum (fun k ↦ positiveExcessDensity p (k + 9) * ((p : ℝ) ^ (k + 9)) ^ ((5 : ℝ) / 6))
        (2 * (1 - x ^ 6) ^ 2 * x ^ 15 * (1 - x)⁻¹) := by
      convert (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (2 * (1 - x ^ 6) ^ 2 * x ^ 15)
        using 1
      funext k
      rw [hBound]
      simp only [show k + 9 ≠ 0 by omega, show 5 ≤ k + 9 by omega,
        show ¬(k + 9 = 1 ∨ k + 9 = 2) by omega,
        show ¬(k + 9 = 4 ∨ k + 9 = 6 ∨ k + 9 = 7 ∨ k + 9 = 8) by omega, ↓reduceIte]
      ring
    rw [← hasSum_nat_add_iff' 9]
    convert htail using 1
    have hOneSubNe : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hBound]
    norm_num
    rw [largePrimeEulerFactor, ← hx, ← hPowSix, largePrimeFactorPolynomial,
      show ((p : ℝ) ^ 2)⁻¹ = (x ^ 6) ^ 2 by rw [hPowSix, one_div, inv_pow]]
    field_simp
    ring
  · have hSumLeOne : x ^ 5 + x ^ 6 ≤ 1 := by
      have hPowTenLe : x ^ 10 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hx1.le (by norm_num)
      nlinarith
    have hTailNonneg : 0 ≤ x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
        3 * x ^ 14 + x ^ 15 + x ^ 16 := by positivity
    have hu : 0 ≤ 1 - x ^ 6 := by linarith
    rw [largePrimeEulerFactor, ← hx, ← hPowSix, largePrimeFactorPolynomial]
    nlinarith [mul_nonneg (pow_nonneg hx0.le 7) (sub_nonneg.mpr hSumLeOne), mul_nonneg hu hTailNonneg]

end ArithmeticResults.ConductorCount2

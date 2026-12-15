/- Reading edition
Bounds naive heights of S-integral points by a constant times 1 plus coefficient height
plus the sum of log p over S, then assembles an S-integral point count bound.
-/

module
public import P.Consequences.E.EllipticDivisibilityExplicitStatements

@[expose] public section

namespace ArithmeticResults

open Real WeierstrassCurve

private theorem log_two_le_height_bound (A B : ℤ) : Real.log 2 ≤ shortCurveHeight A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem sum_log_primes_nonneg (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem naive_height_le_of_S_integral {c : ℝ}
    (hc : SIntegralXHeightBound c) {A B : ℤ} (hd : shortDiscriminantFactor A B ≠ 0) (S : Finset ℕ)
    (Q : ShortCurvePoint A B) (hQ : IsSIntegralPoint S Q) :
    Q.naiveHeight ≤ c * (1 + shortCurveHeight A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have hCurveEq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [shortWeierstrassCurve] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y hCurveEq hQ

theorem s_integral_point_bound : SIntegralMultipleOfHeightBounds := by
  intro c D hH hHeightBound hSup hHeightLower A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := hHeightLower
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := shortCurveHeight A B
  set s := ∑ p ∈ S, Real.log p
  have hLogTwoLe : Real.log 2 ≤ J := log_two_le_height_bound A B
  have hLogTwoGt : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hTwoThirdsLtJ : (2 : ℝ) / 3 < J := lt_of_lt_of_le hLogTwoGt hLogTwoLe
  have hJPos : 0 < J := by linarith
  have hs : 0 ≤ s := sum_log_primes_nonneg S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hConstEight : ((heightDiffConstant : ℕ) : ℝ) = 8 := by norm_num [heightDiffConstant]
  have hHeightSmul : canonicalHeight4 (n • P) = (n : ℝ) ^ 2 * canonicalHeight4 P := hH.2.1 A B hd P n
  have hCanonLower : 1 / (D : ℝ) * J ≤ canonicalHeight4 P := hL A B hd hR P hP
  have hCanonUpper : canonicalHeight4 (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (hHeightBound A B hd (n • P))).2
    rw [hConstEight] at this
    linarith
  have hNaiveBound := naive_height_le_of_S_integral hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * canonicalHeight4 P :=
    mul_le_mul_of_nonneg_left hCanonLower hX
  have hNSqBound : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have hConstBound : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left hTwoThirdsLtJ.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [hConstEight, hgoal, le_div_iff₀ hJPos]
  nlinarith [mul_le_mul_of_nonneg_left hConstBound hD.le]

end ArithmeticResults

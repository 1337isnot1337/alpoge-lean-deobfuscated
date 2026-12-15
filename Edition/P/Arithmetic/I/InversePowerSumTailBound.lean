/- Reading edition
Bounds the sum of d⁻ˢ over Y < d ≤ Z by Y^(1−s)/(s−1) for s greater than one and positive
Y.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2

private lemma sum_Ioc_neg_rpow_le_of_le {s : ℝ} (hs : 1 < s) {Y Z : ℕ} (hY : 1 ≤ Y) (hYLeZ : Y ≤ Z) :
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (Y : ℝ) ^ (1 - s) / (s - 1) := by
  have hYPos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (Y : ℝ) Z) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hYPos hx.1) hxy (by linarith)
  have hsum := hanti.sum_le_integral_Ico hYLeZ
  have hSumReindex : ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) = ∑ i ∈ Finset.Ico Y Z, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.sum_Ico_add' (fun d : ℕ => (d : ℝ) ^ (-s)), Finset.Ico_add_one_add_one_eq_Ioc]
  have hint : ∫ x in (Y : ℝ)..(Z : ℝ), x ^ (-s) = ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) := by
    rw [integral_rpow]
    · ring_nf
    · right
      refine ⟨by linarith, fun h0 => ?_⟩
      rw [Set.uIcc_of_le (by exact_mod_cast hYLeZ)] at h0
      linarith [h0.1]
  rw [hSumReindex]
  refine hsum.trans (le_of_eq_of_le hint ?_)
  have hZPowNonneg : 0 ≤ (Z : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) =
      ((Y : ℝ) ^ (1 - s) - (Z : ℝ) ^ (1 - s)) / (s - 1) := by
    rw [← neg_sub, ← neg_sub s 1, neg_div_neg_eq]
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem power_sum_tail_bound : PowerSumTailBound := by
  intro s hs
  refine ⟨1 / (s - 1), fun Y Z hY => ?_⟩
  rcases le_total Y Z with hYLeZ | hScaledBound12
  · rw [one_div_mul_eq_div]
    exact sum_Ioc_neg_rpow_le_of_le hs hY hYLeZ
  · rw [Finset.Ioc_eq_empty_of_le hScaledBound12, Finset.sum_empty]
    have : 0 < s - 1 := by linarith
    positivity

end ArithmeticCore.PolynomialValues2

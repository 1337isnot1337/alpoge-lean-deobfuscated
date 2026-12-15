/- Reading edition
Bounds the sum of d raised to −s over Y < d ≤ Z by M times Y raised to 1 − s when s ≥ 1 +
1/M.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

private lemma sum_rpow_neg_Ioc_le {s : ℝ} (hs : 1 < s) {Y Z : ℕ} (hY : 1 ≤ Y) (hYLe6 : Y ≤ Z) :
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (Y : ℝ) ^ (1 - s) / (s - 1) := by
  have hYPos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (Y : ℝ) Z) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hYPos hx.1) hxy (by linarith)
  have hsum := hanti.sum_le_integral_Ico hYLe6
  have hSumReindex : ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) = ∑ i ∈ Finset.Ico Y Z, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.sum_Ico_add' (fun d : ℕ => (d : ℝ) ^ (-s)), Finset.Ico_add_one_add_one_eq_Ioc]
  have hint : ∫ x in (Y : ℝ)..(Z : ℝ), x ^ (-s) = ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) := by
    rw [integral_rpow]
    · ring_nf
    · right
      refine ⟨by linarith, fun h0 => ?_⟩
      rw [Set.uIcc_of_le (by exact_mod_cast hYLe6)] at h0
      linarith [h0.1]
  rw [hSumReindex]
  refine hsum.trans (le_of_eq_of_le hint ?_)
  have hZPowNonneg : 0 ≤ (Z : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) =
      ((Y : ℝ) ^ (1 - s) - (Z : ℝ) ^ (1 - s)) / (s - 1) := by
    rw [← neg_sub, ← neg_sub s 1, neg_div_neg_eq]
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma inv_sub_one_le {M : ℕ} {s : ℝ} (hM : 1 ≤ M) (hs : 1 + 1 / (M : ℝ) ≤ s) :
    1 / (s - 1) ≤ (M : ℝ) := by
  have hMPos17 : (0 : ℝ) < M := by exact_mod_cast hM
  have hinv : 0 < 1 / (M : ℝ) := by positivity
  rw [div_le_iff₀ (by linarith)]
  have h : 1 / (M : ℝ) * M = 1 := by field_simp
  nlinarith

theorem negative_power_sum_bound : NegativePowerSumBound := by
  intro M s hM hs Y Z hY
  have hMPos17 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs1 : 1 < s := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  have hYPowNonneg : 0 ≤ (Y : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_total Y Z with hYLe6 | hScaledBound12
  · refine (sum_rpow_neg_Ioc_le hs1 hY hYLe6).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_sub_one_le hM hs) hYPowNonneg
  · rw [Finset.Ioc_eq_empty_of_le hScaledBound12, Finset.sum_empty]
    positivity

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2

/- Reading edition
Shows that for sufficiently large x the initial error is nonnegative, the dyadically
amplified error is at most one and the normalized final error is at most x⁻ᴬ.
-/

module

public import P.Zeta.D.DyadicDepthPowerBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation

theorem eventually_normalized_error_le_rpow_neg {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) (d : ℕ) (hd : 1 ≤ d) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
      0 ≤ errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) ∧
      (2 : ℝ) ^ binaryPrecision A x * (errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * binaryPrecision A x / x ^ c₀) ≤ 1 ∧
      scaledErrorBound (binaryPrecision A x) (64 * n) (invSqrtGridCard N n M) (errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀)) (x ^ c₀)
          (Real.sqrt (N * n * M * (fiftyTimes n + 1) * d * 4 * n)) /
        Real.sqrt ((N * n * M * ((fiftyTimes n + 1) * 2 ^ binaryPrecision A x) : ℕ) : ℝ) ≤ x ^ (-A) := by
  have hTwoAAddSevenNonneg : 0 ≤ 2 * A + 7 := by linarith
  have hc0 : 2 * A + 20 ≤ c₀ := by linarith [abs_nonneg aQ]
  refine ⟨max (max 1 (2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25)))) (7 + 4 * (d : ℝ)), ?_⟩
  intro x hx n hn hnx N M hN hM hNM
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxK : 2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25)) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxd : 7 + 4 * (d : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNLeX : (n : ℝ) ≤ x := by
    calc (n : ℝ) ≤ x ^ (0.9 : ℝ) := hnx
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have m1 : x ^ (2 * A + 7) * x ^ (2 : ℝ) * x ^ (-(3 * A + 12)) ≤ x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hPowMulSqDecay : x ^ (2 * A + 7) * x ^ (2 : ℝ) * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hPowMulXDecay : x ^ (2 * A + 7) * x * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
    have h : x ^ (2 * A + 7) * x ^ (1 : ℝ) * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rwa [Real.rpow_one] at h
  have hPowDecay : x ^ (2 * A + 7) * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hinv : x ^ (-1 : ℝ) * (2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25))) ≤ 1 := by
    rw [Real.rpow_neg_one, inv_mul_le_iff₀ hx0]; linarith
  have hDegreeBound7 : stageCount2 d n ≤ 2601 * d * n ^ 2 := by
    unfold stageCount2 fiftyTimes
    have h1 : 50 * n * (50 * n + 1) / 2 ≤ 50 * n * (50 * n + 1) := Nat.div_le_self _ _
    have h2 : n ≤ n ^ 2 := by nlinarith
    calc d * (50 * n * (50 * n + 1) / 2 + (50 * n + 1) * n)
        ≤ d * (50 * n * (50 * n + 1) + (50 * n + 1) * n) := by gcongr
      _ ≤ 2601 * d * n ^ 2 := by nlinarith [Nat.mul_le_mul_left (51 * d) h2]
  have hCountLeDXSq : (stageCount2 d n : ℝ) ≤ 2601 * d * x ^ (2 : ℝ) := by
    have h1 : (stageCount2 d n : ℝ) ≤ 2601 * d * (n : ℝ) ^ 2 := by exact_mod_cast hDegreeBound7
    have h2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hNLeX 2
    rw [Real.rpow_two]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2601 * d)]
  have hLogBaseTwoLeTwoX : Real.logb 2 x ≤ 2 * x := by
    rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [Real.log_le_sub_one_of_pos hx0, Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hx0.le]
  have hg : (binaryPrecision A x : ℝ) ≤ (4 * A + 25) * x := by
    have := dyadicDepth_le_log_bound hA hx1
    linarith [mul_le_mul_of_nonneg_left hLogBaseTwoLeTwoX hTwoAAddSevenNonneg]
  have hS : 1 / x ^ c₀ = x ^ (-c₀) := by rw [Real.rpow_neg hx0.le, one_div]
  have he0 : 0 < x ^ (-(3 * A + 12)) := Real.rpow_pos_of_pos hx0 _
  have hs0 : 0 < x ^ (-c₀) := Real.rpow_pos_of_pos hx0 _
  have hXPowPos : 0 < x ^ (2 * A + 7) := Real.rpow_pos_of_pos hx0 _
  have hAXEstimate := pow_dyadicDepth_upper hA hx1
  have hAXAux := pow_dyadicDepth_lower hA hx1
  have hP0 : (0 : ℝ) < 2 ^ binaryPrecision A x := by positivity
  have hCountNonneg : (0 : ℝ) ≤ stageCount2 d n := Nat.cast_nonneg _
  have hErrorTermNonneg : 0 ≤ errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) := by
    unfold errorBudget3
    rw [hS]
    have := mul_nonneg hCountNonneg (add_pos he0 hs0).le
    linarith
  have h2 : (2 : ℝ) ^ binaryPrecision A x * (errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * binaryPrecision A x / x ^ c₀) ≤ 1 := by
    have hErrorSumLe : errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * binaryPrecision A x / x ^ c₀ ≤
        2601 * d * x ^ (2 : ℝ) * (x ^ (-(3 * A + 12)) + x ^ (-c₀)) + 4 * x ^ (-c₀) +
          3 * ((4 * A + 25) * x) * x ^ (-c₀) := by
      unfold errorBudget3
      rw [div_eq_mul_one_div (3 * (binaryPrecision A x : ℝ)), hS]
      linarith [mul_le_mul_of_nonneg_right hCountLeDXSq (add_pos he0 hs0).le,
        mul_le_mul_of_nonneg_right hg (mul_pos three_pos hs0).le]
    have hnn : 0 ≤ errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * binaryPrecision A x / x ^ c₀ :=
      add_nonneg hErrorTermNonneg (div_nonneg (by positivity) (Real.rpow_pos_of_pos hx0 _).le)
    calc (2 : ℝ) ^ binaryPrecision A x * (errorBudget3 d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * binaryPrecision A x / x ^ c₀)
        ≤ 2 ^ 11 * x ^ (2 * A + 7) * (2601 * d * x ^ (2 : ℝ) * (x ^ (-(3 * A + 12)) + x ^ (-c₀)) +
            4 * x ^ (-c₀) + 3 * ((4 * A + 25) * x) * x ^ (-c₀)) :=
          mul_le_mul hAXEstimate hErrorSumLe hnn (mul_pos (by norm_num) hXPowPos).le
      _ ≤ x ^ (-1 : ℝ) * (2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25))) := by
          linarith [mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 2 ^ 11 * 2601 * d),
            mul_le_mul_of_nonneg_left hPowMulSqDecay (by positivity : (0 : ℝ) ≤ 2 ^ 11 * 2601 * d),
            mul_le_mul_of_nonneg_left hPowDecay (by norm_num : (0 : ℝ) ≤ 2 ^ 13),
            mul_le_mul_of_nonneg_left hPowMulXDecay (by linarith : (0 : ℝ) ≤ 2 ^ 11 * 3 * (4 * A + 25))]
      _ ≤ 1 := hinv
  refine ⟨hErrorTermNonneg, h2, ?_⟩
  have hS1 : 1 / x ^ c₀ ≤ 1 := by
    rw [hS]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hpP : x ^ (A + 2) ≤ Real.sqrt ((2 : ℝ) ^ binaryPrecision A x) := by
    apply (Real.le_sqrt (Real.rpow_nonneg hx0.le _) hP0.le).mpr
    have e : (x ^ (A + 2)) ^ 2 = x ^ (2 * A + 4) := by
      rw [pow_two, ← Real.rpow_add hx0]; congr 1; ring
    rw [e]
    calc x ^ (2 * A + 4) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ 2 ^ binaryPrecision A x := by linarith
  have hxp : x ^ 2 ≤ x ^ (-A) * Real.sqrt ((2 : ℝ) ^ binaryPrecision A x) := by
    calc x ^ 2 = x ^ (-A) * x ^ (A + 2) := by
          rw [← Real.rpow_add hx0, show -A + (A + 2) = (2 : ℝ) by ring, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpP (Real.rpow_pos_of_pos hx0 _).le
  have h7 : 7 + 4 * (d : ℝ) * n ≤ x ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hNLeX (by positivity : (0 : ℝ) ≤ 4 * d),
      mul_le_mul_of_nonneg_right hxd hx0.le]
  have key : ∀ (Θ a eL S ρ D sQ r t p : ℝ), 1 ≤ Θ → (2 : ℝ) ^ binaryPrecision A x * (eL + 3 * binaryPrecision A x / S) ≤ 1 →
      1 / S ≤ 1 → a = sQ⁻¹ → 1 ≤ sQ → 1 ≤ r → t ≤ 4 * d * n → ρ = sQ * (r * t) →
      D = sQ * (r * p) → 0 < p → x ^ 2 ≤ x ^ (-A) * p →
      (3 * ((2 : ℝ) ^ binaryPrecision A x / Θ * (eL + 3 * binaryPrecision A x / S) + 1 / S) / a + ρ + 1) / D ≤ x ^ (-A) := by
    intro Θ a eL S ρ D sQ r t p hΘ hP hS1 ha hSQ hr ht hρ hD hp hxp
    have h1 : (2 : ℝ) ^ binaryPrecision A x / Θ * (eL + 3 * binaryPrecision A x / S) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
    have hst : (2 : ℝ) ^ binaryPrecision A x / Θ * (eL + 3 * binaryPrecision A x / S) + 1 / S ≤ 2 := by linarith
    have hsQNonneg : 0 ≤ sQ := by linarith
    have hsr : 1 ≤ sQ * r := one_le_mul_of_one_le_of_one_le hSQ hr
    have hSQMulRNonneg : 0 ≤ sQ * r := by linarith
    rw [hD, ha, div_le_iff₀ (mul_pos (by linarith) (mul_pos (by linarith) hp)), div_inv_eq_mul, hρ]
    generalize (2 : ℝ) ^ binaryPrecision A x / Θ * (eL + 3 * binaryPrecision A x / S) + 1 / S = u at hst ⊢
    linarith [mul_le_mul_of_nonneg_right hst hsQNonneg, mul_le_mul_of_nonneg_left ht hSQMulRNonneg,
      mul_le_mul_of_nonneg_left h7 hSQMulRNonneg, mul_le_mul_of_nonneg_left hr hsQNonneg,
      mul_le_mul_of_nonneg_left hxp hSQMulRNonneg]
  have ha : (invSqrtGridCard N n M : ℝ) = (Real.sqrt ((N : ℝ) * n * M))⁻¹ := by
    unfold invSqrtGridCard
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    simp only [Nat.cast_mul]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  have hOneLeProduct : (1 : ℝ) ≤ (N : ℝ) * n * M := by
    have h : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hn) hM
    simpa only [Nat.cast_mul] using h
  have hOneLeSqrt : 1 ≤ Real.sqrt ((N : ℝ) * n * M) :=
    le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt hOneLeProduct)
  have hr1 : 1 ≤ Real.sqrt (50 * (n : ℝ) + 1) :=
    le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt (by linarith))
  have hy : (1 : ℝ) ≤ 4 * d * n := by
    have := mul_le_mul hOneLeD hn1 zero_le_one (by linarith)
    linarith
  have ht : Real.sqrt (4 * d * n) ≤ 4 * d * n := by
    calc Real.sqrt (4 * d * n) ≤ Real.sqrt ((4 * d * n) ^ 2) := Real.sqrt_le_sqrt (by
        linarith [mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ 4 * d * n)])
      _ = 4 * d * n := Real.sqrt_sq (by positivity)
  have hρ : Real.sqrt (N * n * M * (fiftyTimes n + 1) * d * 4 * n) =
      Real.sqrt ((N : ℝ) * n * M) * (Real.sqrt (50 * (n : ℝ) + 1) * Real.sqrt (4 * d * n)) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 50 * (n : ℝ) + 1 by positivity) (4 * d * n),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ (N : ℝ) * n * M by positivity)]
    congr 1; simp only [fiftyTimes]; push_cast; ring
  have hden : Real.sqrt ((N * n * M * ((fiftyTimes n + 1) * 2 ^ binaryPrecision A x) : ℕ) : ℝ) =
      Real.sqrt ((N : ℝ) * n * M) * (Real.sqrt (50 * (n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ binaryPrecision A x)) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 50 * (n : ℝ) + 1 by positivity) ((2 : ℝ) ^ binaryPrecision A x),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ (N : ℝ) * n * M by positivity)]
    congr 1; simp only [fiftyTimes]; push_cast; ring
  rw [hρ, hden]
  unfold scaledErrorBound
  exact key _ _ _ _ _ _ _ _ _ _ (by linarith) h2 hS1 ha hOneLeSqrt hr1 ht rfl rfl
    (Real.sqrt_pos.mpr hP0) hxp

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

/- Reading edition
Proves the log norm of zero vanishes and the log norm of a product is at most the sum of
log norms, deriving bounds on selected products and level parameters.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirementsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open NumberField
open ArithmeticCore.HeightElimination (logHouse)
open ArithmeticCore.E.PositivelyHomogeneous (hSecondCoord weightDenominator levelWeight3)

namespace SelectedProductBounds

variable {F : Type} [Field F] [NumberField F]

theorem log_norm_zero (hH : HouseAndLogNormLaws) : logNorm2 (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : logHouse (0 : 𝓞 F) = 0 := by simp [ArithmeticCore.HeightElimination.logHouse, NumberField.house]
  linarith

theorem log_norm_mul_prod_le (hH : HouseAndLogNormLaws) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    logNorm2 (M * ∏ i ∈ Finset.range t, f i) ≤ logNorm2 M + ∑ i ∈ Finset.range t, logNorm2 (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end SelectedProductBounds

open SelectedProductBounds in
theorem selected_product_and_level_bounds_holds : selectedProductAndLevelBounds := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hBound hz hg hM hCondition
  have hkPos2 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hkPos2
  have hkPosReal : (0 : ℝ) < k := by linarith
  have hkNe : (k : ℝ) ≠ 0 := ne_of_gt hkPosReal
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkPosReal
  have hL : ∀ j, 0 ≤ logNorm2 (z (u j)) ∧ logNorm2 (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hzNe : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, log_norm_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : large_level s z u M ≠ 0 := by
    unfold large_level
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hzNe j j.isLt
  have hCastEq : ((weightDenominator k : ℕ) : ℝ) = 4 * k := by simp [weightDenominator]
  have hCardBoundCast : ((hSecondCoord k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [hSecondCoord]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgLower, hgUpper, hγ'⟩ := hg j hj
    have hFourKPos : (0 : ℝ) < 4 * k := by linarith
    have e1 : levelWeight3 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [levelWeight3, hCastEq]
    refine ⟨?_, hzNe j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgLower (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold large_level
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hCastEq]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) hFourKPos.le
    · have e2 : (g j : ℝ) * (logNorm2 (z (u j)) / ((weightDenominator k : ℕ) * J)) = (g j * (logNorm2 (z (u j)) / J)) / (4 * k) := by
        rw [hCastEq]; field_simp
      rw [e1, e2, hCardBoundCast]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hPowLe : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have hInvLe : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hDivLe : (γ j + 1 / k) / (4 * k) ≤ (g j * (logNorm2 (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have hLogRatioLe : logNorm2 (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hBound]; linarith [(hL j).2]
      have hLogRatioNonneg : 0 ≤ logNorm2 (z (u j)) / J := div_nonneg (hL j).1 hBound.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgLower
      have := mul_le_mul hgk hLogRatioLe hLogRatioNonneg (by linarith)
      nlinarith
  · have hLogBound : logNorm2 (large_level s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold large_level
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (log_norm_mul_prod_le hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, logNorm2 (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hCardBoundCast, hCastEq]
    have hOneLePow : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hOneLePow (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end ArithmeticCore.NumberFields.PositivelyHomogeneous

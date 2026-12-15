/- Reading edition
Combines scale, exponential, and normalized order estimates to bound a composite error by
100ε times a sixth power and the eighth root of θ0 + T⁻¹.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import P.Zeta.E.EighthRootErrorEstimates

@[expose] public section

noncomputable section

namespace ZetaTheory.SmallDigitFold.EighthRootErrorBounds

theorem combined_error_le_eighth_root {β betaScale2 coords4 T eps3 η t witness14 coeff2 lo hi k Or ny secondNorm crossTerm3 ε totalError2 : ℝ}
    (hβ : 0 < β) (hBetaLe15 : β ≤ betaScale2) (hOneLeBound5 : 1 ≤ coords4) (hT : 100 ≤ T) (hθ₀ : 0 ≤ eps3) (hX : eps3 + T⁻¹ < 1)
    (hEtaPos10 : 0 < η) (hη : η ≤ 1 / 50) (hInvEtaLe4 : η⁻¹ ≤ coords4)
    (hScalarCondition : 0 ≤ t) (ht : t ≤ β * coords4) (hWitnessNonneg : 0 ≤ witness14) (hPb : witness14 ≤ coords4 ^ 3) (hPbPrimeNonneg : 0 ≤ coeff2) (hPolyAux3 : coeff2 ≤ coords4 ^ 3)
    (hLoNonneg : 0 ≤ lo) (hlo : coeff2 * lo ≤ β * coords4) (hHiNonneg4 : 0 ≤ hi) (hhi : hi ≤ β * coords4) (hk : 0 ≤ k)
    (hOr : Or = k * betaScale2 * (hi * eps3 + β * T ^ 2 * T ^ (-8 : ℤ)))
    (hNyNonneg : 0 ≤ ny) (hny : ny ^ 2 ≤ coords4) (hSecondNonneg3 : 0 ≤ secondNorm) (hSecondLe3 : secondNorm ^ 2 ≤ coords4) (hCrossNonneg : 0 ≤ crossTerm3) (hNormPos10 : crossTerm3 ≤ 2 * coords4)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (hDef14 : totalError2 = coeff2 * (lo * eps3 + 20 * β * T ^ (-20 : ℤ) + Or / (k * betaScale2)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * betaScale2 ^ 2)) :
    t * eps3 + witness14 * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * secondNorm + ε * ny) +
        crossTerm3 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (totalError2 + t * secondNorm * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / betaScale2))) ≤
      ε * (100 * coords4 ^ 6 * (eps3 + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have hTPos : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hPowEight : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have hPowNine : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have hPowTwenty : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have hBetaTPowEq : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [hPowEight]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ hTPos.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [hBetaTPowEq] at hOr
  rw [hPowEight, hPowTwenty] at hDef14
  rw [hPowEight, hPowNine, hPowTwenty]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr hTPos
  generalize T⁻¹ = s at hs0 hX hOr hDef14 ⊢
  have hu0 : 0 < eps3 + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (eps3 + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have hWPowEight : w ^ 8 = eps3 + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hWSqLe : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have hWFourLeSq : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : eps3 + s ≤ w ^ 4 := by
    rw [← hWPowEight]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, hcSpec⟩ := one_sub_exp_neg_pos_and_lower_bound hEtaPos10 hη hInvEtaLe4
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hBetaLe : β ≤ 2 * coords4 * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right hcSpec hβ.le]
  have hNyLe : ny ≤ coords4 := le_of_sq_le_of_one_le hNyNonneg hOneLeBound5 hny
  have hSplitLe : secondNorm ≤ coords4 := le_of_sq_le_of_one_le hSecondNonneg3 hOneLeBound5 hSecondLe3
  have hSumLe : hi * eps3 + β * s ^ 6 ≤ β * coords4 * (eps3 + s) := by
    have h1 : hi * eps3 ≤ β * coords4 * eps3 := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * coords4 := le_mul_of_one_le_right (by positivity) hOneLeBound5
    linarith
  obtain ⟨hNonnegA, hNonnegB, -, hVarFormula, hVarLower, hVarUpper⟩ :=
    normalized_order_bounds hβ hBetaLe15 hOneLeBound5 hk hu0 hWPowEight (by positivity) hSumLe hOr
  subst hDef14
  exact combined_error_le_scaled_root hβ hOneLeBound5 hs0 hθ₀ hX hw0.le huw hWFourLeSq hWSqLe hε0 hBetaLe hScalarCondition ht hPb hPolyAux3 hlo hNyNonneg hNyLe
    hSecondNonneg3 hSplitLe hNormPos10 hNonnegA hNonnegB hVarFormula hVarLower hVarUpper

end ZetaTheory.SmallDigitFold.EighthRootErrorBounds

/- Reading edition
Establishes exponential and square root inequalities and combines bounds on normalized
terms to control a composite error by 100ε times a sixth power and an eighth root scale.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace ZetaTheory.SmallDigitFold.EighthRootErrorBounds

theorem one_sub_exp_neg_pos_and_lower_bound {η coords4 : ℝ} (hEtaPos10 : 0 < η) (hη : η ≤ 1 / 50) (hInvEtaLe4 : η⁻¹ ≤ coords4) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * coords4 * (1 - Real.exp (-η)) := by
  have hOneSubEtaLeExp : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hExpMulOneAddEtaLeOne : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have hHalfLeExp : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left hHalfLeExp hEtaPos10.le
  have hEtaLeTwoMulGap : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have hOneLeMulEta : 1 ≤ coords4 * η := by
    have := mul_le_mul_of_nonneg_right hInvEtaLe4 hEtaPos10.le
    rwa [inv_mul_cancel₀ hEtaPos10.ne'] at this
  have hPos16 : 0 ≤ coords4 := le_trans (inv_pos.mpr hEtaPos10).le hInvEtaLe4
  have hScaledBound := mul_le_mul_of_nonneg_left hEtaLeTwoMulGap hPos16
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) hEtaPos10], by linarith⟩

theorem le_of_sq_le_of_one_le {x Z : ℝ} (hx : 0 ≤ x) (hDataZ : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem normalized_order_bounds {β betaScale2 coords4 k Or X U w : ℝ} (hβ : 0 < β) (hBetaLe15 : β ≤ betaScale2) (hOneLeBound5 : 1 ≤ coords4) (hk : 0 ≤ k)
    (hU : 0 < U) (hWPow : w ^ 8 = U) (hXNonneg8 : 0 ≤ X) (hXLe8 : X ≤ β * coords4 * U)
    (hOr : Or = k * betaScale2 * X) :
    0 ≤ Or / (k * betaScale2) ∧ Or / (k * betaScale2) ≤ β * coords4 * U ∧
      0 ≤ β * Or / (k * betaScale2 ^ 2) ∧ β * Or / (k * betaScale2 ^ 2) ≤ β * coords4 * U ∧
      0 ≤ √(2 * Or / k) / betaScale2 ∧ √(2 * Or / k) / betaScale2 ≤ 2 * coords4 * w ^ 4 := by
  have hBetaPos : 0 < betaScale2 := by linarith
  have hPos16 : 0 < coords4 := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have hKNeZero : k ≠ 0 := hkp.ne'
    have hBetaNeZero : betaScale2 ≠ 0 := hBetaPos.ne'
    have hOrDivKBeta : Or / (k * betaScale2) = X := by rw [hOr]; field_simp
    have hScaled11 : β * Or / (k * betaScale2 ^ 2) = β * X / betaScale2 := by rw [hOr]; field_simp
    have hTwoOrDivK : 2 * Or / k = 2 * betaScale2 * X := by rw [hOr]; field_simp
    rw [hOrDivKBeta, hScaled11, hTwoOrDivK]
    refine ⟨hXNonneg8, hXLe8, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ hBetaPos]
      have h1 := mul_le_mul_of_nonneg_left hBetaLe15 hXNonneg8
      have h2 := mul_le_mul_of_nonneg_right hXLe8 hBetaPos.le
      linarith
    · rw [div_le_iff₀ hBetaPos, Real.sqrt_le_left (by positivity)]
      have e : (2 * coords4 * w ^ 4 * betaScale2) ^ 2 = 4 * coords4 ^ 2 * betaScale2 ^ 2 * U := by rw [← hWPow]; ring
      rw [e]
      have h1 : β * coords4 * U ≤ betaScale2 * coords4 * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBetaLe15 hPos16.le) hU.le
      have h2 : coords4 ≤ coords4 ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ betaScale2 ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (hXLe8.trans h1) (by positivity : (0 : ℝ) ≤ 2 * betaScale2)
      have h5 : 0 ≤ betaScale2 ^ 2 * U * coords4 ^ 2 := by positivity
      linarith

theorem combined_error_le_scaled_root {β coords4 s eps3 w t witness14 coeff2 lo ny secondNorm crossTerm3 ε extraA extraB extraC : ℝ}
    (hβ : 0 < β) (hOneLeBound5 : 1 ≤ coords4) (hs0 : 0 < s) (hθ₀ : 0 ≤ eps3) (hSumLt2 : eps3 + s < 1)
    (hw0 : 0 ≤ w) (huw : eps3 + s ≤ w ^ 4) (hWFourLe : w ^ 4 ≤ w ^ 2) (hWSqLe : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (hBetaLeEpsMul : β ≤ 2 * coords4 * ε) (hScalarCondition : 0 ≤ t) (ht : t ≤ β * coords4)
    (hPb : witness14 ≤ coords4 ^ 3) (hPolyAux3 : coeff2 ≤ coords4 ^ 3)
    (hlo : coeff2 * lo ≤ β * coords4) (hNyNonneg : 0 ≤ ny) (hny : ny ≤ coords4) (hSecondNonneg3 : 0 ≤ secondNorm) (hSecondLe3 : secondNorm ≤ coords4)
    (hNormPos10 : crossTerm3 ≤ 2 * coords4) (hNonnegA : 0 ≤ extraA) (hPeriodBound : extraA ≤ β * coords4 * (eps3 + s))
    (hYPowOne : extraB ≤ β * coords4 * (eps3 + s)) (hVarLower : 0 ≤ extraC) (hVarUpper : extraC ≤ 2 * coords4 * w ^ 4) :
    t * eps3 + witness14 * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * secondNorm + ε * ny) +
        crossTerm3 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (coeff2 * (lo * eps3 + 20 * β * s ^ 20 + extraA) + β * (ny + 1) * s ^ 8 + extraB +
            t * secondNorm * (4 * s ^ 9 + extraC))) ≤
      ε * (100 * coords4 ^ 6 * w) := by
  have hPos16 : 0 < coords4 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hSLeThetaAddS : s ≤ eps3 + s := by linarith
  have hThetaLe7 : eps3 ≤ eps3 + s := by linarith
  have hSPowLeThetaAddS : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ eps3 + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans hSLeThetaAddS
  have hDataZ : ∀ m n : ℕ, m ≤ n → coords4 ^ m ≤ coords4 ^ n := fun m n h => pow_le_pow_right₀ hOneLeBound5 h
  have hBetaMulSumNonneg : 0 ≤ β * (eps3 + s) := by positivity
  have hThetaAddSLeW : eps3 + s ≤ w := huw.trans (hWFourLe.trans hWSqLe)
  have hTMulThetaBound : t * eps3 ≤ 2 * coords4 ^ 2 * ε * (eps3 + s) := by
    have a := mul_le_mul ht hThetaLe7 hθ₀ (by positivity : 0 ≤ β * coords4)
    have b := mul_le_mul_of_nonneg_right hBetaLeEpsMul (by positivity : 0 ≤ coords4 * (eps3 + s))
    linarith
  have hBetaPowTwentyBound : 20 * β * s ^ 20 ≤ 20 * β * (eps3 + s) :=
    mul_le_mul_of_nonneg_left (hSPowLeThetaAddS 20 (by norm_num)) (by positivity)
  have hScaledBetaPowBound : witness14 * (20 * β * s ^ 20) ≤ 40 * coords4 ^ 4 * ε * (eps3 + s) := by
    have b := mul_le_mul hPb hBetaPowTwentyBound (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right hBetaLeEpsMul (by positivity : 0 ≤ 20 * coords4 ^ 3 * (eps3 + s))
    linarith
  have hSplitLe : t * secondNorm ≤ 2 * coords4 ^ 3 * ε := by
    have a := mul_le_mul ht hSecondLe3 hSecondNonneg3 (by positivity)
    have b := mul_le_mul_of_nonneg_right hBetaLeEpsMul (by positivity : 0 ≤ coords4 * coords4)
    linarith
  have hPowNineTermBound : 4 * s ^ 9 * (t * secondNorm + ε * ny) ≤ 12 * coords4 ^ 3 * ε * (eps3 + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (hDataZ 1 3 (by norm_num)) hε0.le
    have e : t * secondNorm + ε * ny ≤ 3 * coords4 ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (eps3 + s) by linarith [hSPowLeThetaAddS 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have hCombinedBound2 : coeff2 * (lo * eps3 + 20 * β * s ^ 20 + extraA) + β * (ny + 1) * s ^ 8 + extraB ≤
      50 * coords4 ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo hThetaLe7 hθ₀ (by positivity : 0 ≤ β * coords4)
    have a2 := mul_le_mul hPolyAux3 hBetaPowTwentyBound (by positivity) (by positivity)
    have a3 := mul_le_mul hPolyAux3 hPeriodBound hNonnegA (by positivity)
    have hBetaNyProductLe := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ coords4 + 1) hβ.le)
      (hSPowLeThetaAddS 8 (by norm_num)) (by positivity) (by positivity)
    have hInterpA := mul_le_mul_of_nonneg_right (hDataZ 1 4 (by norm_num)) hBetaMulSumNonneg
    have hCubeToFourthMulLe := mul_le_mul_of_nonneg_right (hDataZ 3 4 (by norm_num)) hBetaMulSumNonneg
    have z0 := mul_le_mul_of_nonneg_right (hDataZ 0 4 (by norm_num)) hBetaMulSumNonneg
    have hCombinedBound : coeff2 * (lo * eps3 + 20 * β * s ^ 20 + extraA) + β * (ny + 1) * s ^ 8 + extraB ≤
        25 * coords4 ^ 4 * (β * (eps3 + s)) := by simp only [pow_zero, pow_one] at z0 hInterpA; linarith
    have c := mul_le_mul_of_nonneg_right hBetaLeEpsMul (by positivity : 0 ≤ 25 * coords4 ^ 4 * (eps3 + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * coords4 ^ 5 * ε)
    linarith
  have hScaledTTermBound : t * secondNorm * (4 * s ^ 9 + extraC) ≤ 12 * coords4 ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + extraC ≤ 6 * coords4 * w ^ 4 := by
      have := hSPowLeThetaAddS 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right hOneLeBound5 (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul hSplitLe a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * coords4 * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ coords4 + 1) (hSPowLeThetaAddS 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right hOneLeBound5 (by positivity : 0 ≤ eps3 + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * coords4)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (coeff2 * (lo * eps3 + 20 * β * s ^ 20 + extraA) + β * (ny + 1) * s ^ 8 + extraB +
        t * secondNorm * (4 * s ^ 9 + extraC)) ≤ (12 * coords4 ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add hCombinedBound2 hScaledTTermBound) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have hInterpA := mul_le_mul_of_nonneg_right (hDataZ 1 6 (by norm_num)) p
    have hFourthToSixthMulLe := mul_le_mul_of_nonneg_right (hDataZ 4 6 (by norm_num)) p
    have hFifthToSixthMulLe := mul_le_mul_of_nonneg_right (hDataZ 5 6 (by norm_num)) p
    have hSixthMulEpsSqNonneg : 0 ≤ coords4 ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at hInterpA
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (coeff2 * (lo * eps3 + 20 * β * s ^ 20 + extraA) + β * (ny + 1) * s ^ 8 + extraB +
        t * secondNorm * (4 * s ^ 9 + extraC))) ≤ 12 * coords4 ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have hSqrtProductLe := mul_le_mul hNormPos10 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (eps3 + s) ≤ ε * w := mul_le_mul_of_nonneg_left hThetaAddSLeW hε0.le
  have hScaled11 : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left hWSqLe hε0.le
  have p2 : 0 ≤ ε * (eps3 + s) := by positivity
  have hEpsMulWSqNonneg : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (hDataZ 2 6 (by norm_num)) q p2 (by positivity)
  have hCubeProductLeSixth := mul_le_mul (hDataZ 3 6 (by norm_num)) q p2 (by positivity)
  have hFourthProductLeSixth := mul_le_mul (hDataZ 4 6 (by norm_num)) q p2 (by positivity)
  have hFourthScaledLeSixth := mul_le_mul (hDataZ 4 6 (by norm_num)) hScaled11 hEpsMulWSqNonneg (by positivity)
  have hSixthMulEpsWNonneg : 0 ≤ coords4 ^ 6 * (ε * w) := by positivity
  linarith

end ZetaTheory.SmallDigitFold.EighthRootErrorBounds

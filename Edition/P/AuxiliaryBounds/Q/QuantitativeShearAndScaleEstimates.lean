/- Reading edition
Bounds entries of integer shear matrices, computes a determinant from their first rows,
and establishes logarithmic and polynomial estimates for auxiliary scales.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.AuxiliaryBounds.F.FibreInterpolationTransferBounds
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.C.ColumnSpanFiltration

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_ratio_le_one_eighth {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hXPos : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have hXSeventhNonneg : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have hConstLeXCube : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right hConstLeXCube hXSeventhNonneg
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem house_shear_entry_le2 (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((upperShear2 ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [upperShear2, h0, h1, ha] <;> linarith

theorem shear_first_rows_det_eq_sub (a a' : ℤ) :
    upperShear2 ((a : ℤ) : 𝓞 L) 0 0 * upperShear2 ((a' : ℤ) : 𝓞 L) 0 1 - upperShear2 ((a : ℤ) : 𝓞 L) 0 1 * upperShear2 ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [upperShear2]
  ring

theorem auxiliary_scale_bounds {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem le_one_of_sq_le_half2 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem log_product_scale_bounds {Hn k count3 : ℕ} {T R B basePoint6 : ℝ} (hHnPos2 : (0 : ℝ) < Hn) (hKPos5 : (0 : ℝ) < k) (hDenomFactorPos : 0 < basePoint6)
    (hLogHnLeT : Real.log Hn ≤ T) (hCountLeR : (count3 : ℝ) ≤ R) (hRatioEq8 : (k : ℝ) + T + R + B + 1 ≤ basePoint6) (hB0 : 0 ≤ B)
    (hKRLeS : (k : ℝ) * count3 ≤ basePoint6) (hOneLe29 : (1 : ℝ) ≤ k) (hSizePos2 : 0 ≤ R) :
    Real.log (2 * Hn * k * count3) ≤ basePoint6 ∧ Real.log (2 * Hn * ((k : ℝ) * count3 + 1)) ≤ 2 * basePoint6 := by
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * count3) ≤ basePoint6 := by
    rcases Nat.eq_zero_or_pos count3 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact hDenomFactorPos.le
    · have hOneLeBase : (1 : ℝ) ≤ count3 := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos hHnPos2) hKPos5).ne' (lt_of_lt_of_le one_pos hOneLeBase).ne',
        Real.log_mul (mul_pos two_pos         hHnPos2).ne' hKPos5.ne', Real.log_mul two_ne_zero hHnPos2.ne']
      have hLogLeSubOne := Real.log_le_sub_one_of_pos hKPos5
      have hLogBaseLeSubOne := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeBase)
      linarith only [hLogTwoLeOne, hLogLeSubOne, hLogBaseLeSubOne, hLogHnLeT, hCountLeR, hRatioEq8, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * count3 + 1)) ≤ 2 * basePoint6 := by
    have hp1 : (0 : ℝ) < (k : ℝ) * count3 + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos hHnPos2).ne' hp1.ne', Real.log_mul two_ne_zero hHnPos2.ne']
    have hLogPLeSubOne := Real.log_le_sub_one_of_pos hp1
    linarith only [hLogTwoLeOne, hLogPLeSubOne, hLogHnLeT, hKRLeS, hRatioEq8, hOneLe29, hSizePos2, hB0]
  exact ⟨hL, hL2⟩

theorem scaled_polynomial_error_le_one_eighth {D c B basePoint6 K Λ k T R : ℝ} (hK : K = 1 / (8 * basePoint6)) (hThreeHundredLeS : 300 ≤ basePoint6) (hΛ : basePoint6 ^ 10 ≤ Λ)
    (hCLeS : c ≤ basePoint6) (hRatioEq8 : k + T + R + B + 1 ≤ basePoint6) (hOneLe29 : 1 ≤ k) (hSizePos2 : 0 ≤ R) (hTPos4 : 0 ≤ T) (hS1 : 1 ≤ basePoint6)
    (hSLeFourth : basePoint6 ≤ basePoint6 ^ 4) (hDNonneg7 : 0 ≤ D) (hDLeS : D ≤ basePoint6) (hDenomFactorPos : 0 < basePoint6) :
    D * (B + 4 * basePoint6 ^ 4 + c * basePoint6 * (2 * basePoint6 / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine scaled_ratio_le_one_eighth hThreeHundredLeS hΛ ?_
  have e : c * basePoint6 * (2 * basePoint6 / (1 / 4)) = c * (8 * basePoint6 ^ 2) := by ring
  have hCMulEightSSqLe : c * (8 * basePoint6 ^ 2) ≤ basePoint6 * (8 * basePoint6 ^ 2) := mul_le_mul_of_nonneg_right hCLeS (by positivity)
  have hBLeS : B ≤ basePoint6 := by linarith only [hRatioEq8, hOneLe29, hSizePos2, hTPos4]
  have hSCubeLeFourth : basePoint6 ^ 3 ≤ basePoint6 ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSMulEightSSqEq : basePoint6 * (8 * basePoint6 ^ 2) = 8 * basePoint6 ^ 3 := by ring
  have hBounds2 : B + 4 * basePoint6 ^ 4 + c * basePoint6 * (2 * basePoint6 / (1 / 4)) ≤ 13 * basePoint6 ^ 4 := by
    linarith only [e, hCMulEightSSqLe, hSMulEightSSqEq, hSCubeLeFourth, hBLeS, hSLeFourth]
  have h1 := mul_le_mul_of_nonneg_left hBounds2 hDNonneg7
  have h2 : D * (13 * basePoint6 ^ 4) ≤ basePoint6 * (13 * basePoint6 ^ 4) := mul_le_mul_of_nonneg_right hDLeS (by positivity)
  have hSMulThirteenSFourthEq : basePoint6 * (13 * basePoint6 ^ 4) = 13 * basePoint6 ^ 5 := by ring
  have hSFifthLeSixth : basePoint6 ^ 5 ≤ basePoint6 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, hSMulThirteenSFourthEq, hSFifthLeSixth, pow_nonneg hDenomFactorPos.le 6]

theorem quadratic_product_le_scale_bound {k r s c l S B : ℝ} (hCLeS : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (hDenomFactorPos : 0 < S)
    (hOneLeC8 : 1 ≤ c) (hL : l ≤ S) (hSLeKB : s ≤ k * B) (hBS : k * B ≤ S) (hKRLeS : k * r ≤ S) (hs0 : 0 ≤ s)
    (hQuadraticTermNonneg : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul hCLeS hsq (sq_nonneg _) hDenomFactorPos.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [hOneLeC8]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb hDenomFactorPos.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have hBounds2 : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, hSLeKB, hBS]
  have hTwoKRLeTwoS : 2 * k * r ≤ 2 * S := by linarith only [hKRLeS]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right hTwoKRLeTwoS (by linarith only [hs0, hQuadraticTermNonneg])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left hBounds2 (by linarith only [hDenomFactorPos])

end ZeroEstimates.Field.Quantitative2

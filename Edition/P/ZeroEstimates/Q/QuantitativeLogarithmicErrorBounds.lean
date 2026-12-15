/- Reading edition
Derives explicit bounds of S⁻⁹ and ℓL⁴² for two expressions involving logarithmic factors
under polynomial growth and scale separation hypotheses.
-/

module
public import P.ZeroEstimates.S.ScaleHierarchyDenominatorErrorBound
public import P.ZeroEstimates.E.ErrorNumeratorScaleHierarchyBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2
namespace LogarithmicErrorBounds

theorem scaled_log_error_le_inv_pow_nine {S G L l B Q Λ k R d supportedSet : ℝ} (hS : 100 ≤ S) (hSPowLeG2 : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (hLPowLe2 : L ^ 40 ≤ S) (hL : 2 ≤ L) (hOneLe29 : 1 ≤ k) (hkLeLSq : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (hOneLeL3 : 1 ≤ l) (hLPowLeG : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (hLogQBound6 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (hdNonneg : 0 ≤ d) (hdc : d ≤ supportedSet) (hCPowTenLeS : supportedSet ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (supportedSet / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans hSPowLeG2
  have hHundredLeG : 100 ≤ G := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have hOneLeL : 1 ≤ L := by linarith
  have hLLeG : L ≤ G := ((le_self_pow₀ hOneLeL (by norm_num)).trans hLPowLe2).trans hSLeG2
  have hSmallLLeG : l ≤ G := (le_self_pow₀ hOneLeL3 (by norm_num)).trans hLPowLeG
  have hNonneg23 : 0 ≤ k := by linarith
  have hRNonneg : 0 ≤ R := by linarith
  have hSmallLNonneg : 0 ≤ l := by linarith
  have hGSqEqMul : G ^ 2 = G * G := by ring
  have hKLeGSq : k ≤ G ^ 2 := hkLeLSq.trans (pow_le_pow_left₀ (by linarith) hLLeG 2)
  have hSmallLMulLSqLeGCube : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) hLLeG 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul hSmallLLeG h1 (by positivity) hGNonneg
      _ = G ^ 3 := by ring
  have hOneLeGCube : 1 ≤ G ^ 3 := one_le_pow₀ hOneLeG
  have hTenThousandLeGSq : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul hHundredLeG hHundredLeG (by norm_num) hGNonneg
    linarith
  have hRLeGFifth : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hTenThousandLeGSq (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg hNonneg23 hRNonneg; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul hKLeGSq hRLeGFifth hRNonneg (by positivity)
        _ = G ^ 7 := by ring
    have hGEighthEqMul : G ^ 8 = G * G ^ 7 := by ring
    have hOneLeGSeventh : 1 ≤ G ^ 7 := one_le_pow₀ hOneLeG
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [hGEighthEqMul]; linarith
  have hKSuccLeGCube : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ hOneLeG
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have hSmallLBLeGSq : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB hSmallLNonneg
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul hLPowLeG hSLeG2 (by linarith) hGNonneg
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left hSmallLBLeGSq hNonneg23
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right hKLeGSq (by positivity)
      _ = G ^ 4 := by ring
  have hLogBound2 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have hKMulLeGTenth : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul hKLeGSq hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) hKMulLeGTenth (by positivity) hGNonneg
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have hLogQLeG : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have hLogKLeGSq : Real.log k ≤ G ^ 2 := (Real.log_le_self hNonneg23).trans hKLeGSq
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have hGLeGEleventh : G ≤ G ^ 11 := le_self_pow₀ hOneLeG (by norm_num)
    have hGSqLeGEleventh : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have hTotalLeGPow : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have hGTwentyNineEqMul : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [hGTwentyNineEqMul]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left hTotalLeGPow (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hSNinthPos : 0 < S ^ 9 := by positivity
  have hCLeS : supportedSet ≤ S := by
    rcases le_or_gt supportedSet 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hCPowTenLeS
  have hc0 : 0 ≤ supportedSet := hdNonneg.trans hdc
  have hScaledDCLeGSq : d * supportedSet / 1000 ≤ G ^ 2 := by
    have h1 : d * supportedSet ≤ S * S := mul_le_mul (hdc.trans hCLeS) hCLeS hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul hSLeG2 hSLeG2 (by linarith) hGNonneg
    have h3 : 0 ≤ d * supportedSet := mul_nonneg hdNonneg hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have hSNinthLeGNinth : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) hSLeG2 9
    have hEightThousandLeGSq : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hOneLeG (by norm_num)
      _ ≤ Λ := hΛ
  have hScaledDCNonneg : 0 ≤ d * supportedSet / 1000 := by have := mul_nonneg hdNonneg hc0; linarith
  have key : d * supportedSet / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul hScaledDCLeGSq hN h (by positivity)
    · have h1 : d * supportedSet / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hScaledDCNonneg h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (supportedSet / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * supportedSet / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ hLambdaPos, inv_mul_eq_div, le_div_iff₀ hSNinthPos]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key hSNinthPos.le
    _ ≤ Λ := hfin

theorem log_ratio_le_scale_mul_pow_forty_two {S L l a lq k R d supportedSet : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hLPowLe2 : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (hLogLLe : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (hQNonneg2 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (hThreeLeK : 3 ≤ k) (hkLeLSq : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (hOneLeD9 : 1 ≤ d) (hdc : d ≤ supportedSet) (hExpNonneg3 : supportedSet ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + supportedSet * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have hLFortiethLeS : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLPowLe2
  have h0 := ZeroEstimates.error_quotient_le_mul_pow_forty hS hL hLFortiethLeS hl hLogLLe ha0 ha hQNonneg2 hq hThreeLeK hkLeLSq hR1 hR
  have hOneLeL3 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have hKSmallLPos : 0 < k * l := by positivity
  rw [div_le_iff₀ hKSmallLPos] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have hThirtySixLeFourKSqR : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have hLogBound2 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLogProductSplit : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hOneLeD9
  have hLogDLeL : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ supportedSet := by linarith
  have hA : supportedSet * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : supportedSet * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul hExpNonneg3 (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) hLogBound2
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have hNonneg23 : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : supportedSet * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [hLogProductSplit]
    calc supportedSet * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (supportedSet * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA hNonneg23
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg hQNonneg2 hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end LogarithmicErrorBounds
end ZeroEstimates.Field.Quantitative2

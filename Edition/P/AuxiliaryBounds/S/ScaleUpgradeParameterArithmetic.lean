/- Reading edition
Collects elementary real inequalities among powers of T ≥ 100 used to upgrade scales,
producing the integer quotients and the error comparisons against Λ required by later
estimates.
-/

module
public import P.AuxiliaryBounds.W.WideScaleParameterEstimates
public import P.AuxiliaryBounds.A.AuxiliaryIntegerScaleSelection

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2.ScaleUpgrade
open ZeroEstimates.WideScaleEstimates

theorem scale_param_chain {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T ^ 3)
    (hD1 : 1 ≤ D) (hHNonneg : 0 ≤ H) (hH : H ≤ 2 * T ^ 41)
    (hDTLe : D * T ^ (12 * cS + 265) ≤ 2 * Q) (hQUpper11 : Q ≤ 2 * U * T ^ 41) (hQLower13 : U * T ^ 41 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hTPowMono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ hOneLeT16 hab
  have hTPowLarge2 : (0:ℝ) < T ^ 41 := pow_pos hTPos4 _
  have hsq : H ^ 2 ≤ 4 * T ^ 82 := by
    have e : 4 * T ^ 82 = (2 * T ^ 41) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ hHNonneg hH 2
  have hDTPowLeFourU : D * T ^ (12 * cS + 224) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 265) ≤ 4 * U * T ^ 41 := by linarith
    have hsplit : T ^ (12 * cS + 265) = T ^ (12 * cS + 224) * T ^ 41 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hTPowLarge2
  have hUNonneg : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 224) := by positivity
    linarith
  have hULeQ : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 41 := mul_le_mul_of_nonneg_left (one_le_pow₀ hOneLeT16) hUNonneg
    linarith
  have hTCubeNonneg : (0:ℝ) ≤ T ^ 3 := by positivity
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T ^ 3 * (2 * T ^ 41) := by
      rcases le_total 0 P with hP0 | hP0
      · exact mul_le_mul hP hH hHNonneg hTCubeNonneg
      · have : P * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP0 hHNonneg
        have : 0 ≤ T ^ 3 * (2 * T ^ 41) := by positivity
        linarith
    have h2 : P * H * D * T ^ 41 ≤ T ^ 3 * (2 * T ^ 41) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 85 ≤ T ^ (12 * cS + 265) := by
      have e : T ^ (12 * cS + 265) = T ^ 85 * T ^ (12 * cS + 180) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) :=
        le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using hTPowMono 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTPos4 85).le
      linarith
    have h4 : D * (4 * T ^ 85) ≤ D * T ^ (12 * cS + 265) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T ^ 3 * (2 * T ^ 41) * D * T ^ 41 = 2 * (D * T ^ 85) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 82) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have hSixteenTPowLe : 16 * T ^ (82 + 3 * cS) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (82 + 3 * cS) * T ^ (9 * cS + 142) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) :=
        le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using hTPowMono 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTPos4 (82 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (82 + 3 * cS)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left hSixteenTPowLe hD0
    have e : D * (4 * T ^ 82) * T ^ (3 * cS) = 4 * (D * T ^ (82 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (82 + 3 * cS)) = 16 * (D * T ^ (82 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hDHSqNonneg : 0 ≤ D * H ^ 2 := by positivity
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T ^ 3 * (D * (4 * T ^ 82)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) hDHSqNonneg (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hTPos4 (4 * (3 * cS + 30) + 4)).le
    have hSixtyFourTPowLe : 64 * T ^ (12 * cS + 209) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (12 * cS + 209) * T ^ 15 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 15 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using hTPowMono 1 15 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTPos4 (12 * cS + 209)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 209)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left hSixtyFourTPowLe hD0
    have e : 4 * T ^ 3 * (D * (4 * T ^ 82)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 209)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 209 = 12 * cS + 124 + 85 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 209)) = 64 * (D * T ^ (12 * cS + 209)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ hOneLeT16)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, hULeQ⟩

theorem exists_scale_quotients {T β scaleFactor16 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (hOneLeScale10 : 1 ≤ scaleFactor16)
    (hq : scaleFactor16 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (hLogLe50 : Real.log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (hHLower4 : T ^ 41 ≤ h) (hhUpper : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ ceilQuot floorQuot : ℕ, 1 ≤ ceilQuot ∧ 1 ≤ floorQuot ∧ (floorQuot : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * ceilQuot * T ^ (12 * cS + 265) ∧
      P * h * ceilQuot * T ^ 41 ≤ q ∧
      scaleFactor16 * (β * T ^ 3) ^ cS ≤ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧ ((ceilQuot * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ floorQuot ∧
      4 * P * ((ceilQuot * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * floorQuot ∧
      4 * scaleFactor16 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧
      scaleFactor16 * (β * T) ^ ch ≤ (floorQuot : ℝ) ∧ (floorQuot : ℝ) ≤ Real.exp T ∧
      scaleFactor16 * (β * T) ^ ch ≤ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * floorQuot ∧
      10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((ceilQuot * h ^ 2 : ℕ) : ℝ) ∧
      10 * scaleFactor16 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (floorQuot : ℝ) ≤ q ∧ ((ceilQuot * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hyBoundPos : (0:ℝ) < scaleFactor16 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3 =
      (12 * cS + 265) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have hOneLeBeta : 1 ≤ β := le_trans (one_le_pow₀ hOneLeT16) hβ
  clear hβ
  have hTLeBetaT : T ≤ β * T := le_mul_of_one_le_left hTPos4.le hOneLeBeta
  have hBetaLeBetaT : β ≤ β * T := le_mul_of_one_le_right (by linarith) hOneLeT16
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hHundredLeB : 100 ≤ B := by linarith
  have hOneLeBPow : 1 ≤ B ^ E := one_le_pow₀ hB1
  have hTPowKPos : 0 < T ^ k := pow_pos hTPos4 _
  have hTPowFortyOnePos : 0 < T ^ 41 := pow_pos hTPos4 _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have hYBoundProductLeQ : scaleFactor16 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc scaleFactor16 * T ^ k * T ^ 41 * B ^ E ≤ scaleFactor16 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = scaleFactor16 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have hPowLeQ : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ scaleFactor16 * B ^ E := by nlinarith
      nlinarith [mul_pos hTPowKPos (pow_pos hTPos4 41)]
    linarith
  have hTPowLarge2 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ hOneLeT16
  have hQPos : 0 < Q := by nlinarith [mul_pos hTPowKPos (pow_pos hTPos4 41)]
  set ceilQuot := ⌈Q / T ^ k⌉₊ with hCeilSpec
  set floorQuot := ⌊Q / T ^ 41⌋₊ with hLogQUpper
  have hOneLeQDiv : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ hTPowKPos]; nlinarith
  have hD1 : Q / T ^ k ≤ ceilQuot := Nat.le_ceil _
  have hCeilLtSucc : (ceilQuot : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hQLeCeilMul : Q ≤ ceilQuot * T ^ k := by rw [div_le_iff₀ hTPowKPos] at hD1; linarith
  have hDTLe : (ceilQuot : ℝ) * T ^ k ≤ 2 * Q := by
    have : (ceilQuot : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (ceilQuot : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have hTPowMulSqLe : T ^ 41 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hOneLeT16 (by omega)
  have hTwoLeQuot : 2 ≤ Q / T ^ 41 := by
    rw [le_div_iff₀ hTPowFortyOnePos]
    have h2 : (2:ℝ) ≤ T ^ 2 := by nlinarith
    have : T ^ 41 * 2 ≤ T ^ 41 * T ^ 2 := mul_le_mul_of_nonneg_left h2 hTPowFortyOnePos.le
    linarith
  have hQuotFloorLeQuot : (floorQuot : ℝ) ≤ Q / T ^ 41 := Nat.floor_le (by positivity)
  have hQuotLtFloorAddOne : Q / T ^ 41 < floorQuot + 1 := Nat.lt_floor_add_one _
  have hQLower13 : (floorQuot : ℝ) * T ^ 41 ≤ Q := by rw [le_div_iff₀ hTPowFortyOnePos] at hQuotFloorLeQuot; linarith
  have hQUpper11 : Q ≤ 2 * floorQuot * T ^ 41 := by
    have : Q / T ^ 41 ≤ 2 * floorQuot := by linarith
    rw [div_le_iff₀ hTPowFortyOnePos] at this; linarith
  have hOneLeCeil : (1 : ℝ) ≤ ceilQuot := by linarith
  have hOneLeFloor : (1 : ℝ) ≤ floorQuot := by linarith
  have hD0 : (0:ℝ) < ceilQuot := by linarith
  have hhNonneg : (0 : ℝ) ≤ h := by positivity
  have hOneLeTPowEightyTwo : (1 : ℝ) ≤ T ^ 82 := one_le_pow₀ hOneLeT16
  have hTPowEightyTwoLeHSq : T ^ 82 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 82 = (T ^ 41) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ hTPowFortyOnePos.le hHLower4 2
  have hCeilLeMulSq : (ceilQuot : ℝ) ≤ ceilQuot * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans hOneLeTPowEightyTwo hTPowEightyTwoLeHSq) hD0.le; linarith
  have hYBNonneg : 0 ≤ scaleFactor16 * B ^ E := by positivity
  have hYBLeCeil : scaleFactor16 * B ^ E ≤ ceilQuot := by
    have h0 : scaleFactor16 * B ^ E ≤ scaleFactor16 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left hTPowLarge2 hYBNonneg; linarith
    have h1 : scaleFactor16 * B ^ E * T ^ 41 * T ^ k ≤ ceilQuot * T ^ k := by
      have e : scaleFactor16 * B ^ E * T ^ 41 * T ^ k = scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 hTPowKPos
    linarith
  have hTwoTPowLeProduct : (2 : ℝ) * T ^ 41 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ hOneLeT16 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this hTPowFortyOnePos.le
    linarith
  have hyBoundBPowLeQuotFloor : scaleFactor16 * B ^ E ≤ floorQuot := by
    have h1 : scaleFactor16 * B ^ E * (2 * T ^ 41) ≤ scaleFactor16 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left hTwoTPowLeProduct hYBNonneg
    have h2 : scaleFactor16 * B ^ E * (2 * T ^ 41) ≤ floorQuot * (2 * T ^ 41) := by
      have e : scaleFactor16 * B ^ E * (T ^ k * T ^ 41) = scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (floorQuot : ℝ) * (2 * T ^ 41) = 2 * floorQuot * T ^ 41 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hyBoundBPowLeQ : scaleFactor16 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 41) hOneLeT16] : (1:ℝ) ≤ 2 * T ^ 41) hTwoTPowLeProduct
    have := mul_le_mul_of_nonneg_left h1 hYBNonneg
    have e : scaleFactor16 * B ^ E * (T ^ k * T ^ 41) = scaleFactor16 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((ceilQuot * h ^ 2 : ℕ) : ℝ) = ceilQuot * (h : ℝ) ^ 2 := by push_cast; ring
  have hELower : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, hCostLeSize⟩ := large_power_implies_scale_bounds hT hOneLeBeta hB hτ hOneLeScale10 hELower hyBoundBPowLeQuotFloor
  obtain ⟨hScaledLe, hTagCapacity, hIndexCardLe, hCostLeSize2⟩ := large_power_implies_scale_bounds hT hOneLeBeta hB hτ hOneLeScale10 hELower (le_trans hYBLeCeil hCeilLeMulSq)
  obtain ⟨-, -, -, hCostLeSize3⟩ := large_power_implies_scale_bounds hT hOneLeBeta hB hτ hOneLeScale10 hELower hyBoundBPowLeQ
  rw [hk] at hDTLe
  obtain ⟨u1, hLeMul, hTripleDifferenceZero, u4, hComparison⟩ := scale_param_chain (H := (h : ℝ)) hT hP hOneLeCeil hhNonneg hhUpper hDTLe hQUpper11 hQLower13
  have hQLeExpT : Q ≤ Real.exp T := (Real.log_le_iff_le_exp hQPos).1 hLogLe50
  refine ⟨ceilQuot, floorQuot, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast hOneLeCeil, by exact_mod_cast hOneLeFloor, hQLower13, ?_, u1, hScaledLe, hLeMul, hTripleDifferenceZero, hIndexCardLe, a2, hComparison.trans hQLeExpT, hTagCapacity,
    u4.trans (hComparison.trans hQLeExpT), hCostLeSize, hCostLeSize2, hCostLeSize3, hComparison, u4.trans hComparison⟩
  have := mul_pos hD0 hTPowKPos
  linarith


theorem error_terms_le_lambda {T β Λ d supportedSet : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (hPowDvdPow : 0 ≤ d) (hd : d ≤ T) (hWNonneg12 : 0 ≤ supportedSet) (hLeT6 : supportedSet ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨t1, t2, hEstimateAux, hOrthogonalConclusion, hOrthogonalStatements⟩ := wide_scale_size_and_error_bounds (ch := ch + 2) (cS := cS) (N := N) hT hβ hΛ hN1 hN
  have hTPos4 : (0:ℝ) < T := by linarith
  have hOneLeT16 : (1:ℝ) ≤ T := by linarith
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ hOneLeT16
  have hTPowChLeTPowChAddTwo : T ^ ch ≤ T ^ (ch + 2) := pow_le_pow_right₀ hOneLeT16 (by omega)
  have hTR : T * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 := by
    have e1 : T ^ (ch + 2) = T * T * T ^ ch := by rw [pow_add]; ring
    have h2 : (2:ℝ) ≤ T * T ^ ch := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ T - 1) (by linarith : (0:ℝ) ≤ T * T ^ ch - 2)]
  have hdR : d * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 :=
    (mul_le_mul_of_nonneg_right hd (by linarith)).trans hTR
  have hcR : supportedSet * (T ^ ch + 2) ≤ 2000 * (T ^ (ch + 2) + 2) :=
    (mul_le_mul_of_nonneg_right hLeT6 (by linarith)).trans (hTR.trans (by linarith))
  have hOneLeNReal : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have he0 : (0:ℝ) < (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hx : (0:ℝ) < 2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right (by nlinarith) he0.le)
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ hOneLeT16)
  have hX : N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    have p1 : (N : ℝ) * (β * T ^ ch) ≤ N * (β * T ^ (ch + 2)) := by gcongr
    have p2 : supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤
        2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
      have hNN : (0:ℝ) ≤ N * N := by positivity
      calc supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
          = (supportedSet * (T ^ ch + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_right hcR (mul_nonneg hNN hLogRatioNonneg)
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hNN) (by positivity)
        _ = _ := by ring
    linarith
  have hLogSumNonneg : 0 ≤ N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := add_nonneg (by positivity) (mul_nonneg (by positivity) hLogRatioNonneg)
  have hScaledLogSumLe : d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) ≤
      8 * (N * (T ^ (ch + 2) + 2)) * N ^ 3 * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by
    calc d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)))
        = (8 * N * N ^ 3) * (d * (T ^ ch + 2)) * (N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ ch) + supportedSet * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity)) hLogSumNonneg
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  refine ⟨(div_le_div_of_nonneg_right hScaledLogSumLe (by positivity)).trans t1, t2, hEstimateAux, ?_, hX.trans hOrthogonalStatements⟩
  have : 2 * ((N : ℝ) * (T ^ ch + 2)) ≤ 2 * (N * (T ^ (ch + 2) + 2)) := by gcongr
  exact this.trans hOrthogonalConclusion

end ZeroEstimates.Field.Quantitative2.ScaleUpgrade

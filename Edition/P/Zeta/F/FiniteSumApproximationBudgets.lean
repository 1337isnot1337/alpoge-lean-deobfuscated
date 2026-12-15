/- Reading edition
Bounds aggregate radius, logarithmic cost and scaled approximation cost by powers of G and
combines inverse power errors within the target tolerance.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearReductionBounds

theorem finite_sum_approximation_bounds {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hNNonneg : 0 ≤ N := by linarith
  have hHundredTLeTSq : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT hTPos4.le
      _ = T ^ 2 := by ring
  have hTenFourthLeTSq : 10 ^ 4 ≤ T ^ 2 := by linarith
  have hHundredTSqLeTCube : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg hTPos4.le 2)
      _ = T ^ 3 := by ring
  have hTenFourthTLeTCube : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have hTenFourthTCubeLeTFifth : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right hTenFourthLeTSq (pow_nonneg hTPos4.le 3)
      _ = T ^ 5 := by ring
  have hMillionTSqLe : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have hOneLeTPowAddThree : 1 ≤ T ^ (a + 3) := one_le_pow₀ hOneLeT5
  have hTPowAddThreePos : 0 < T ^ (a + 3) := by linarith
  have hTPowMulTFifthLeG : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have hOneLeTFifth : 1 ≤ T ^ 5 := one_le_pow₀ hOneLeT5
  have hTFifthLeG : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg hTPos4.le 5) hOneLeTPowAddThree) hTPowMulTFifthLeG
  have hTPowLeG : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right hTPowAddThreePos.le hOneLeTFifth) hTPowMulTFifthLeG
  have hEightTLeTFifth : 8 * T ≤ T ^ 5 := by linarith
  have hEightTMulPowLeG : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left hEightTLeTFifth hTPowAddThreePos.le
      _ ≤ G := hTPowMulTFifthLeG
  have hGPos : 0 < G := by linarith
  have hEightTLeG : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg hNNonneg (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right hEightTLeG hGPos.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with hXDef5
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [hXDef5, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hOneLeTPowAddThree
  have hXLeGSq : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) hTPowAddThreePos.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left hEightTMulPowLeG hGPos.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hTwoTMulFourTGNonneg : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos hTPos4 hTPos4) hGPos
    nlinarith
  have hNestedNBound : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have hNestedNMulLogXBound := mul_le_mul hNestedNBound hL hLogXNonneg hTwoTMulFourTGNonneg
    have hProductAux11 : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have hGLower5 : 32000 * T ^ 2 ≤ G := by linarith
    have hProductEstimate2 : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have hScaledTSqMulGCubeLe : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right hGLower5 (pow_nonneg hGPos.le 3)
    have hGMulGCubeEqGFourth : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have hProductAux11 : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) hGPos.le
    have hGLower5 : 2 ≤ G * G := by nlinarith
    have hProductEstimate2 : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left hGLower5 (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg hNNonneg hGPos.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNNonneg) hS0) hLogXNonneg)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) hGPos.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ hNNonneg hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have hTPowCubeLeGCube : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hTPowAddThreePos.le hTPowLeG 3
    have hEightLeGTenth : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg hNNonneg 3
    have hEightGSqMulGNonneg : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) hGPos.le
    have hEightGCubeMulGFourthNonneg : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg hEightGSqMulGNonneg (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 hEightGSqMulGNonneg) hTPowCubeLeGCube
            (pow_nonneg hTPowAddThreePos.le 3) hEightGCubeMulGFourthNonneg
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right hEightLeGTenth (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos hTPos4 a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos hTPos4 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem sum_inv_pow_errors_le_inv_pow {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hTNeZero : T ≠ 0 := hTPos4.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos hTPos4 a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ hTNeZero, mul_one]
  have hInvTLeHundredth : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ hTPos4 (by norm_num)]
    norm_num
    linarith
  have hInvTCubeLeInvT : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ hTPos4 (le_self_pow₀ hOneLeT5 (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left hInvTCubeLeInvT hs0.le, mul_le_mul_of_nonneg_left hInvTLeHundredth hs0.le]

end ZetaTheory.IsAdmissibleZeta.ShearReductionBounds

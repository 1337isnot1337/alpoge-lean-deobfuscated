/- Reading edition
Bounds counting, polynomial, derivative, transfer, and quotient estimates by powers of a
common base and combines them into an overall growth estimate.
-/

import P.ExplicitBounds.M.MasterGrowthBound

section

namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds

namespace TransferComplexityGrowth

theorem pow_mono {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem le_pow_of_le_two_pow {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem le_self_pow2 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using pow_mono hB hk

theorem cube_add_bound_le_pow_three {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have hCubeExpand : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem twice_cube_add_linear_le_fourth {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := cube_add_bound_le_pow_three h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem agreement_count_bound_le_pow {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    countingBound2 N s' W ≤ B ^ (6 * a + 4) := by
  unfold countingBound2
  have hB1 : 1 ≤ B := by omega
  have hDoubleWAddOneLe : 2 * W + 1 ≤ B ^ 4 := by have := twice_cube_add_linear_le_fourth hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left hDoubleWAddOneLe N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := pow_mono hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := pow_mono hB1 (by omega)
  have hSixLeBCube : 6 ≤ B ^ 3 := le_pow_of_le_two_pow 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hSixLeBCube h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem auxiliary_count_bound_le_pow {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    pointCountBound N s' W ≤ B ^ (6 * a + 10) := by
  unfold pointCountBound
  have hc := agreement_count_bound_le_pow hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : countingBound2 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have hSixteenLe : 16 ≤ B ^ 4 := le_pow_of_le_two_pow 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (countingBound2 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ hSixteenLe
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem box_polynomial_bound_le_pow_eight {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : auxDegreeBound2 N W D l' ≤ B ^ 8 := by
  unfold auxDegreeBound2
  have h2 : W + N + 2 ≤ B ^ 3 := by have := cube_add_bound_le_pow_three hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := twice_cube_add_linear_le_fourth hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem implicit_derivative_bound_le_cube {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : detQuotSizeBound N g ≤
    B ^ 3 := by
  unfold detQuotSizeBound
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem transfer_bound_le_pow_twelve {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : combinedDegreeBound3 N g W D l' ≤ B ^ 12 := by
  unfold combinedDegreeBound3
  have hB1 : 1 ≤ B := by omega
  have hcs := box_polynomial_bound_le_pow_eight (by omega : a + 2 ≤ B) hN hW hD hl
  have htSpec := implicit_derivative_bound_le_cube hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have hCubeLe9 : B ^ 3 ≤ B ^ 8 := pow_mono hB1 (by norm_num)
  have hBSqLePowEight : B ^ 2 ≤ B ^ 8 := pow_mono hB1 (by norm_num)
  have hThreeLe6 : 4 ≤ B ^ 8 := le_pow_of_le_two_pow 8 (by omega) (by norm_num)
  have hSixteenLe : 16 ≤ B ^ 4 := le_pow_of_le_two_pow 4 (by omega) (by norm_num)
  calc 4 * (auxDegreeBound2 N W D l' + detQuotSizeBound N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ hSixteenLe
    _ = B ^ 12 := by ring

theorem box_quotient_bound_le_pow_twenty_three {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : pointSizeBound N g W D l' ≤ B ^ 23 := by
  unfold pointSizeBound
  have hB1 : 1 ≤ B := by omega
  have hcs := box_polynomial_bound_le_pow_eight (by omega : a + 2 ≤ B) hN hW hD hl
  have htSpec := implicit_derivative_bound_le_cube hB hN
  have hCubeLe9 : B ^ 3 ≤ B ^ 8 := pow_mono hB1 (by norm_num)
  have hThreeLe6 : 3 ≤ B ^ 8 := le_pow_of_le_two_pow 8 (by omega) (by norm_num)
  have h1 : auxDegreeBound2 N W D l' + detQuotSizeBound N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : detQuotSizeBound N g + g + 2 ≤ 2 * B ^ 3 := by
    have := le_self_pow2 hB1 (by norm_num : 1 ≤ 3)
    omega
  have hSixHundredLeBPow : 600 ≤ B ^ 10 := le_pow_of_le_two_pow 10 (by omega) (by norm_num)
  calc 100 * (auxDegreeBound2 N W D l' + detQuotSizeBound N g + 3) * (N + 1) ^ 2 * (detQuotSizeBound N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ hSixHundredLeBPow
    _ = B ^ 23 := by ring

end TransferComplexityGrowth

open TransferComplexityGrowth in
theorem transfer_complexity_growth_bound : TransferComplexityGrowth := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold masterBound baseGrowth
  obtain ⟨B, hBEq⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [hBEq]
  have hB : a + g + 2 ≤ B := hBEq.le
  have hAAddTwoLeB : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hTwoLeB : 2 ≤ B := by omega
  have hvc := auxiliary_count_bound_le_pow hAAddTwoLeB hN hs hW
  have hvs := box_quotient_bound_le_pow_twenty_three hB hN hW hD hl
  have hParameterEstimate := transfer_bound_le_pow_twelve hB hN hW hD hl
  have hcc := agreement_count_bound_le_pow hAAddTwoLeB hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have hEightLeBCube : 8 ≤ B ^ 3 := le_pow_of_le_two_pow 3 hTwoLeB (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := pow_mono hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ hTwoLeB
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hTwoLeB
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := pow_mono hB1 (by omega)
    omega
  · exact hvs.trans (pow_mono hB1 (by omega))
  ·
    have h1 : combinedDegreeBound3 N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : pointCountBound N s' W * pointSizeBound N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (combinedDegreeBound3 N g W D l' + 1) * (pointCountBound N s' W * pointSizeBound N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ hEightLeBCube
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := pow_mono hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := pow_mono hB1 (by omega)
    have := hpos 2
    calc countingBound2 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ hEightLeBCube
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := pow_mono hB1 (by omega)
  ·
    have hc := cube_add_bound_le_pow_three hAAddTwoLeB
    have ht := twice_cube_add_linear_le_fourth hAAddTwoLeB
    have hWAddOneLeBCube : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := le_pow_of_le_two_pow 2 hTwoLeB (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 hWAddOneLeBCube) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := pow_mono hB1 (by omega)
  ·
    exact pow_mono hB1 (by nlinarith)

end ArithBounds.ProjectiveEstimates.TransferCertificate

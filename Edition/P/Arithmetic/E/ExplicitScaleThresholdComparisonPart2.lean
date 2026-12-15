/- Reading edition
Bounds the auxiliary exponent at parameter 2000 by 2¹¹⁰ times 2²⁴ⁿ and uses this estimate
to compare scale thresholds whenever n ≤ m.
-/

import P.Arithmetic.U.UniformScaleBoundForPlainLimitDataPart2

namespace ArithmeticCore.E.Setup2
open ArithmeticCore.E

theorem aux_exponent_2000_le_pow_two (n : ℕ) : combinedGrowthBound 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : hWMeasurable 2000 n ≤ 2001 * A := by
    unfold hWMeasurable
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have hConstPowLe2 : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hA1Le11 : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have hA0Le11 : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at hA1Le11
  rw [pow_zero] at hA0Le11
  have hb : exponentialParameterOffset 2000 n ≤ 2023 * A ^ 11 := by
    unfold exponentialParameterOffset
    omega
  have hc : hEq7 n = 1729 * A := by unfold hEq7; rw [hA]
  have hbc : exponentialParameterOffset 2000 n * hEq7 n ≤ 3497767 * A ^ 12 := by
    calc exponentialParameterOffset 2000 n * hEq7 n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have hA1Le12 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have hA11Le12 : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have hA0Le12 : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at hA1Le12
  rw [pow_zero] at hA0Le12
  have hC : parameterProductMaximum 2000 n ≤ 3497767 * A ^ 12 := by
    unfold parameterProductMaximum
    exact max_le hbc (by omega)
  have hK : combinedParameterBound 2000 n ≤ 7016064 * A ^ 12 := by
    unfold combinedParameterBound
    omega
  have hK2 : combinedParameterBound 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc combinedParameterBound 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : hWMeasurable 2000 n + 1 ≤ 2002 * A := by omega
  have hCubeBound : (hWMeasurable 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (hWMeasurable 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have hA1Le24 : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have hCubeLe7 : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have hA12Le24 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have hPowZeroLe : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at hA1Le24
  rw [pow_zero] at hPowZeroLe
  unfold combinedGrowthBound
  norm_num at hK2 hCubeBound ⊢
  omega

theorem scale_threshold_2000_le_uniform_bound : scaleThresholdLeUniformBound := by
  intro n m hnm
  unfold LatticeExpr importedAuxiliaryConstant
  have h2 : 2 * combinedGrowthBound 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := aux_exponent_2000_le_pow_two n
    calc 2 * combinedGrowthBound 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ combinedGrowthBound 2000 n ≤ 4 ^ combinedGrowthBound 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * combinedGrowthBound 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2

end ArithmeticCore.E.Setup2

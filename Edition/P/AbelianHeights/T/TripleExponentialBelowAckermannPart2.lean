/- Reading edition
Proves 2^(2^(2^(x+2))) ≤ ack 4 (x+5) via the recursion ack 4 (n+1) + 3 = 2^(ack 4 n + 3)
and elementary power estimates.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private theorem ack_four_succ_add_three (n : ℕ) : ack 4 (n + 1) + 3 = 2 ^ (ack 4 n + 3) := by
  have h : ack 4 (n + 1) = ack 3 (ack 4 n) := ack_succ_succ 3 n
  have hThreeLe : 3 ≤ 2 ^ (ack 4 n + 3) :=
    calc 3 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (ack 4 n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h, ack_three]
  omega

private theorem two_mul_pow_le_pow {k m : ℕ} (h : k + 1 ≤ m) : 2 * 2 ^ k ≤ 2 ^ m :=
  calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h

theorem triple_exp_le_ack_four : TowerPowLeAck := by
  intro x
  have h2 : x + 3 ≤ ack 4 (x + 2) + 3 := by
    have := lt_ack_right 4 (x + 2)
    omega
  have h3 : 2 * 2 ^ (x + 2) ≤ ack 4 (x + 3) + 3 :=
    (two_mul_pow_le_pow h2).trans_eq (ack_four_succ_add_three (x + 2)).symm
  have hA : 2 ^ (x + 2) + 1 ≤ ack 4 (x + 3) + 3 := by
    have : 1 ≤ 2 ^ (x + 2) := Nat.one_le_two_pow
    omega
  have h4 : 2 * 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 4) + 3 :=
    (two_mul_pow_le_pow hA).trans_eq (ack_four_succ_add_three (x + 3)).symm
  have hB : 2 ^ 2 ^ (x + 2) + 1 ≤ ack 4 (x + 4) + 3 := by
    have : 1 ≤ 2 ^ 2 ^ (x + 2) := Nat.one_le_two_pow
    omega
  have h5 : 2 * 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5) + 3 :=
    (two_mul_pow_le_pow hB).trans_eq (ack_four_succ_add_three (x + 4)).symm
  have hPowTower : 2 ^ 2 ≤ 2 ^ 2 ^ 2 ^ (x + 2) := by
    have h1 : 1 ≤ 2 ^ (x + 2) := Nat.one_le_two_pow
    have h2' : 2 ^ 1 ≤ 2 ^ 2 ^ (x + 2) := Nat.pow_le_pow_right (by norm_num) h1
    exact Nat.pow_le_pow_right (by norm_num) (by simpa using h2')
  have h7 : (2 : ℕ) ^ 2 = 4 := by norm_num
  omega

end ArithmeticCore.AbelianHeights2

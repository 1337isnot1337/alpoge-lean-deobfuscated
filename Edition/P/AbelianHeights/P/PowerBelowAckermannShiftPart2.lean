/- Reading edition
Proves by induction that if a ≤ ack r x then a raised to 2^j is at most ack (r + 3j) x.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2

namespace ArithmeticCore.AbelianHeights2

theorem pow_le_ack_shift : PowLeAckShift := by
  intro r x a j ha
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have hsq : a ^ 2 ^ (j + 1) = (a ^ 2 ^ j) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hArith : r + 3 * (j + 1) = r + 3 * j + 3 := by omega
    rw [hsq, hArith]
    calc (a ^ 2 ^ j) ^ 2 ≤ (ack (r + 3 * j) x + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_succ_of_le ih) 2
      _ ≤ ack (r + 3 * j + 3) x := ack_add_one_sq_lt_ack_add_three _ _

end ArithmeticCore.AbelianHeights2

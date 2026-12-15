/- Reading edition
Shows the theta dimension bound at level two is dominated by an Ackermann-type tower
function, using that twice ack 5 is at most ack 7.
-/

import P.AbelianHeights.A.AckermannConstantBoundStatementsPart2

namespace ArithmeticCore.AbelianHeights2

private theorem two_mul_ack_five_le_ack_seven (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem theta_level_bound_le_ack : productLevelAckBound := by
  intro g
  have hAckBound : PeriodLatticeRealization.thetaDimensionLevelTwo g ≤ ack 5 (g + 5) := (PeriodLatticeRealization.theta_constants_le_ackermann le_rfl).1 g
  change 2 * PeriodLatticeRealization.thetaDimensionLevelTwo g ≤ ack 10 (g + 5)
  calc 2 * PeriodLatticeRealization.thetaDimensionLevelTwo g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 hAckBound
    _ ≤ ack 7 (g + 5) := two_mul_ack_five_le_ack_seven _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end ArithmeticCore.AbelianHeights2

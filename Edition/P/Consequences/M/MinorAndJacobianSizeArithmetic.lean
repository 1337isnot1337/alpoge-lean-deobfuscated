/- Reading edition
Shows that the explicit size expressions for minors and their ratio Jacobians are bounded
by a common function of the ambient size parameter.
-/

module
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.FormalSize

private theorem sixth_pow_le_size_bound {m : ℕ} (hm : 1 ≤ m) : (m + 2) ^ 6 ≤ Vojta.shiftedPowerTower m := by
  unfold Vojta.shiftedPowerTower
  apply Nat.pow_le_pow_right (by omega)
  calc 6 ≤ 3 ^ 3 := by norm_num
    _ ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem minor_size_le_size_bound {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ Vojta.shiftedPowerTower m := by
  calc n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (2 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ Vojta.shiftedPowerTower m := sixth_pow_le_size_bound hm

theorem ratio_jacobian_size_le_size_bound {m n c : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) (hc : c ≤ m) :
    c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
      2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c) ≤ Vojta.shiftedPowerTower m := by
  calc c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c)
      ≤ m * (m * (2 * m + 4 * (m + 1) ^ 2 + m) + (m + 2 * (m * (2 * m + 4 * (m + 1) ^ 2 + m)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ Vojta.shiftedPowerTower m := sixth_pow_le_size_bound hm

end ArithmeticResults.GeneratedCotangent2.FormalSize

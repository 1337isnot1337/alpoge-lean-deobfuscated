import Notes.ScaleThreshold.Scale

namespace ScaleThreshold

-- Project 01 · P.M52441 · lines 6–70, adapted to the two separate thresholds.
/-- At M = 2000 the combined exponent and the remainder grow at most as a constant times (2^n)^12. -/
theorem exponent_bounds (n : ℕ) :
    combined 2000 n ≤ 2 ^ (12 * n + 24) ∧ remainder 2000 n ≤ 2 ^ (12 * n + 101) := by
  let A := 2 ^ n
  have hn : n < A := Nat.lt_two_pow_self
  have one : 1 ≤ A := Nat.one_le_two_pow
  have mono : Monotone (fun i : ℕ => A ^ i) := fun _ _ h => Nat.pow_le_pow_right one h
  have h₁ : A ≤ A ^ 11 := by simpa using mono (show 1 ≤ 11 by decide)
  have h₂ : A ^ 11 ≤ A ^ 12 := mono (by decide)
  have h₃ : A ^ 3 ≤ A ^ 12 := mono (by decide)
  have base : order 2000 n + 1 ≤ 2001 * A := by
    unfold order
    omega
  -- Round both factors up to powers of two before multiplying.
  have base_pow : 1755 ^ n ≤ A ^ 11 := calc
    _ ≤ (2 ^ 11) ^ n := Nat.pow_le_pow_left (by decide) n
    _ = A ^ 11 := by rw [← pow_mul, mul_comm, pow_mul]
  have b : scale 2000 n ≤ 2048 * A ^ 11 := by unfold scale; omega
  have c : multiplier n ≤ 2048 * A := Nat.mul_le_mul_right A (by decide)
  have product : scale 2000 n * multiplier n ≤ 4194304 * A ^ 12 := calc
    _ ≤ (2048 * A ^ 11) * (2048 * A) := Nat.mul_le_mul b c
    _ = _ := by ring
  have g : growth 2000 n ≤ 4194304 * A ^ 12 := max_le product (by omega)
  have cube : (order 2000 n + 1) ^ 3 ≤ 2001 ^ 3 * A ^ 3 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left base 3
  rw [pow_add, pow_add, Nat.mul_comm 12 n, pow_mul]
  change combined 2000 n ≤ A ^ 12 * 2 ^ 24 ∧ remainder 2000 n ≤ A ^ 12 * 2 ^ 101
  unfold combined remainder
  norm_num at cube ⊢
  omega

/-- Both branches fit in the same double exponential, with slope 13 in the top exponent. -/
theorem uniform (n : ℕ) : threshold 2000 n ≤ 2 ^ 2 ^ (13 * n + 102) := by
  obtain ⟨hK, hR⟩ := exponent_bounds n
  apply max_le
  · calc
      3 ^ remainder 2000 n ≤ (2 ^ 2) ^ remainder 2000 n := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * remainder 2000 n) := (pow_mul ..).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        calc
          _ ≤ 2 * 2 ^ (12 * n + 101) := Nat.mul_le_mul_left 2 hR
          _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  · -- Writing K ≤ 2^e leaves a factor 2e in the exponent of K^(2K).
    have factor : 2 * (12 * n + 24) ≤ 2 ^ (n + 6) := by
      rw [pow_add]
      have h : n < 2 ^ n := Nat.lt_two_pow_self
      norm_num
      omega
    have top : (12 * n + 24) * (2 * combined 2000 n) ≤ 2 ^ (13 * n + 102) := calc
      _ = 2 * (12 * n + 24) * combined 2000 n := by ring
      _ ≤ 2 ^ (n + 6) * 2 ^ (12 * n + 24) := Nat.mul_le_mul factor hK
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (2 ^ (12 * n + 24)) ^ (2 * combined 2000 n) := Nat.pow_le_pow_left hK _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) top

/-- One scale works for every n ≤ m. -/
theorem uniform_bounds {n m : ℕ} (hn : n ≤ m) (J : ℝ)
    (hJ : ((2 ^ 2 ^ (13 * m + 102) : ℕ) : ℝ) ≤ J) : Bounds 2000 n J := by
  apply bounds
  refine le_trans (Nat.cast_le.mpr ?_) hJ
  exact (uniform n).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end ScaleThreshold

/- Reading edition
Constructs stage moduli by rounding quotients down to multiples of a fixed power and
proves divisibility, approximation, successive decay, and positivity bounds.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.LowerBound

open Classical in
def powerCeilingExponent (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def powerCeiling (P : ℕ) (x : ℝ) : ℕ := P ^ powerCeilingExponent P x

def stageDivisor (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := powerCeiling P x ^ (n + 3)

def stageModulus (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := stageDivisor P x n * (q / (stageDivisor P x n * powerCeiling P x ^ j))

def stageDivisorTimesBase (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := stageDivisor P x n * powerCeiling P x

theorem power_ceiling_bounds_and_dvd {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ powerCeiling P x ∧ (powerCeiling P x : ℝ) < P * x ∧ P ∣ powerCeiling P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ powerCeilingExponent P x ∧ 0 < powerCeilingExponent P x ∧
      (P : ℝ) ^ (powerCeilingExponent P x - 1) < x := by
    unfold powerCeilingExponent
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold powerCeiling
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ powerCeilingExponent P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem power_ceiling_pos (P : ℕ) (x : ℝ) : 0 < powerCeiling P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : powerCeilingExponent 0 x = 0 := by
      unfold powerCeilingExponent
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [powerCeiling, h0]
  · unfold powerCeiling
    exact pow_pos hP _

theorem stage_modulus_divisibility (P : ℕ) (x : ℝ) (n q j : ℕ) :
    stageDivisor P x n ∣ stageModulus P x n q j ∧ stageDivisor P x n ∣ stageDivisorTimesBase P x n ∧ powerCeiling P x ∣ stageDivisor P x n := by
  unfold stageModulus stageDivisorTimesBase stageDivisor
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem scaled_stage_modulus_bounds (P : ℕ) (x : ℝ) (n q j : ℕ) :
    stageModulus P x n q j * powerCeiling P x ^ j ≤ q ∧
      (q : ℝ) - stageDivisor P x n * powerCeiling P x ^ j ≤ stageModulus P x n q j * powerCeiling P x ^ j := by
  have hΓ := power_ceiling_pos P x
  have hs : 0 < stageDivisor P x n := by unfold stageDivisor; exact pow_pos hΓ _
  have hsG : 0 < stageDivisor P x n * powerCeiling P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : stageModulus P x n q j * powerCeiling P x ^ j
      = q / (stageDivisor P x n * powerCeiling P x ^ j) * (stageDivisor P x n * powerCeiling P x ^ j) := by
    unfold stageModulus; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < stageModulus P x n q j * powerCeiling P x ^ j + stageDivisor P x n * powerCeiling P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (stageModulus P x n q j : ℝ) * (powerCeiling P x : ℝ) ^ j
      + (stageDivisor P x n : ℝ) * (powerCeiling P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem stage_modulus_succ_mul_le (P : ℕ) (x : ℝ) (n q j : ℕ) :
    stageModulus P x n q (j + 1) * powerCeiling P x ≤ stageModulus P x n q j := by
  unfold stageModulus
  rw [pow_succ, ← mul_assoc (stageDivisor P x n),
    ← Nat.div_div_eq_div_mul q (stageDivisor P x n * powerCeiling P x ^ j) (powerCeiling P x),
    mul_assoc (stageDivisor P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem stage_divisor_le_and_modulus_pos {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : stageDivisor P x n * powerCeiling P x ^ j ≤ q) : stageDivisor P x n ≤ stageModulus P x n q j ∧ 0 < stageModulus P x n q j := by
  have hΓ := power_ceiling_pos P x
  have hs : 0 < stageDivisor P x n := by unfold stageDivisor; exact pow_pos hΓ _
  have hsG : 0 < stageDivisor P x n * powerCeiling P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (stageDivisor P x n * powerCeiling P x ^ j) := Nat.div_pos hq hsG
  unfold stageModulus
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end ZeroEstimates.Field.Quantitative2.LowerBound

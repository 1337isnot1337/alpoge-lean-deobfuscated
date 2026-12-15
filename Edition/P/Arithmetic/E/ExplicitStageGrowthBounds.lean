/- Reading edition
Defines four numerical bounds for successive growth stages and proves that the final bound
dominates earlier geometric terms and the intermediate tenth power plus one.
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ArithmeticCore.FixedDegree2

def stageParameterBound (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def stageGrowthFactor (T g n : ℕ) : ℕ := g * (g + stageParameterBound T g * (n * g + g + 1) + 1)

def stagePowerBound (T g n len : ℕ) : ℕ :=
  ((g + n + g + stageParameterBound T g + 2) * (stageGrowthFactor T g n + 2) ^ len) ^ 10

def stageTotalBound (T g n len : ℕ) : ℕ := stagePowerBound T g n len ^ 3 + stageParameterBound T g + 2 * g + 4

theorem stage_growth_le_total_bound (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    stageGrowthFactor T g n * (stageGrowthFactor T g n + 2) ^ a ≤ stageTotalBound T g n len := by
  unfold stageTotalBound stagePowerBound
  set H := stageGrowthFactor T g n
  set K := g + n + g + stageParameterBound T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem stage_power_add_one_le_total_bound (T g n len : ℕ) :
    stagePowerBound T g n len + 1 ≤ stageTotalBound T g n len := by
  unfold stageTotalBound
  have h : stagePowerBound T g n len ≤ stagePowerBound T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end ArithmeticCore.FixedDegree2

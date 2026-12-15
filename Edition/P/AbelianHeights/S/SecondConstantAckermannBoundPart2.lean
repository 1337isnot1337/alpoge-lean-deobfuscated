/- Reading edition
Bounds a second geometric constant by an Ackermann-type function, using a polynomial in g
below 2^2^(g+2) and an area ratio power estimate.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2


namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private theorem poly_le_double_exp_two (g : ℕ) :
    (2 * (2 * g * g + g + 1) + 3) * (g + 1) + 1 ≤ 2 ^ 2 ^ (g + 2) := by
  have hx : g + 1 ≤ 2 ^ g := g.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have ha : 2 * (2 * g * g + g + 1) + 3 ≤ 11 * 2 ^ g * 2 ^ g := by nlinarith
  have hb : (2 * (2 * g * g + g + 1) + 3) * (g + 1) ≤ 11 * 2 ^ g * 2 ^ g * 2 ^ g :=
    Nat.mul_le_mul ha hx
  have hc : 11 * 2 ^ g * 2 ^ g * 2 ^ g + 1 ≤ 2 ^ (4 * (g + 1)) := by
    have hPowExpand : 2 ^ (4 * (g + 1)) = 16 * (2 ^ g) ^ 4 := by
      rw [mul_comm, pow_mul, pow_succ]; ring
    rw [hPowExpand]
    generalize 2 ^ g = x at h1 ⊢
    have hy : 1 * 1 * 1 ≤ x * x * x := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
    have h4 : x * x * x ≤ x ^ 4 := by
      rw [show x ^ 4 = x * x * x * x by ring]; exact Nat.le_mul_of_pos_right _ h1
    rw [show 11 * x * x * x = 11 * (x * x * x) by ring]; omega
  have hd : 4 * (g + 1) ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
  calc (2 * (2 * g * g + g + 1) + 3) * (g + 1) + 1 ≤ 2 ^ (4 * (g + 1)) := by omega
    _ ≤ 2 ^ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) hd

private theorem area_ratio_le_power_bound {g : ℕ} {c S u : ℝ} (hc : 0 < c) (hu : 1 / c ≤ u)
    (hu1 : 1 ≤ u) (hS0 : 0 ≤ S) (hS : S ≤ (1 + 4 / c ^ 2) ^ g) :
    2 * S / (Real.pi * c ^ 2 / 4) ≤ (8 * u ^ 2) ^ (g + 1) := by
  set t := 1 / c with ht
  have htPos : 0 < t := by positivity
  have htc : t * c = 1 := by rw [ht]; field_simp
  have h4 : 4 / c ^ 2 = 4 * t ^ 2 := by rw [ht]; field_simp
  have htu : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ htPos.le hu 2
  have hbase : 1 + 4 / c ^ 2 ≤ 8 * u ^ 2 := by rw [h4]; nlinarith
  have hS' : S ≤ (8 * u ^ 2) ^ g := hS.trans (pow_le_pow_left₀ (by positivity) hbase g)
  have hq : 2 * S / (Real.pi * c ^ 2 / 4) ≤ 8 * S * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have he : 8 * S * t ^ 2 * (Real.pi * c ^ 2 / 4) = 2 * S * Real.pi := by
      calc 8 * S * t ^ 2 * (Real.pi * c ^ 2 / 4) = 2 * S * Real.pi * (t * c) ^ 2 := by ring
        _ = 2 * S * Real.pi := by rw [htc]; ring
    rw [he]; nlinarith [Real.pi_gt_three]
  calc 2 * S / (Real.pi * c ^ 2 / 4) ≤ 8 * S * t ^ 2 := hq
    _ ≤ 8 * (8 * u ^ 2) ^ g * u ^ 2 := by gcongr
    _ = (8 * u ^ 2) ^ (g + 1) := by ring

theorem second_constant_ack_bound : SecondConstantAckBound := by
  intro hAllG hUniformBound hPeriod g
  set E := 2 * g * g + g + 1
  set c := siegelDomainConstant g
  have hcLower : 1 / (2 : ℝ) ^ E ≤ c := hUniformBound g
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcLower
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  have hu : 1 / c ≤ (2 : ℝ) ^ E := (one_div_le hc0 (by positivity)).mpr hcLower
  have hS0 : 0 ≤ latticeGaussianSum g c := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hq := area_ratio_le_power_bound hc0 hu (one_le_pow₀ (by norm_num)) hS0
    (hPeriod g c hc0 hc1)
  have hFloorLe : ⌊2 * latticeGaussianSum g c / (Real.pi * c ^ 2 / 4)⌋₊ ≤
      (8 * (2 ^ E) ^ 2) ^ (g + 1) := Nat.floor_le_of_le (by push_cast; exact hq)
  have hN : (8 * (2 ^ E) ^ 2) ^ (g + 1) = 2 ^ ((2 * E + 3) * (g + 1)) := by
    rw [pow_mul]; congr 1; ring
  have h2 : 2 ^ 1 ≤ 2 ^ ((2 * E + 3) * (g + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  unfold decayThreshold shiftedAck
  calc ⌊2 * latticeGaussianSum g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2
      ≤ 2 ^ ((2 * E + 3) * (g + 1)) + 2 := by omega
    _ ≤ 2 ^ ((2 * E + 3) * (g + 1) + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) :=
      Nat.pow_le_pow_right (by norm_num) (poly_le_double_exp_two g)
    _ ≤ ack 4 (g + 5) := hAllG g

end ArithmeticCore.AbelianHeights2

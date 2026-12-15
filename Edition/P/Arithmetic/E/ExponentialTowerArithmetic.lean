/- Reading edition
Proves monotonicity and composition laws for base-two exponential towers and derives tower
bounds for successors, sums, products and powers of two.
-/

module
public import P.AdditionalResults.E.ExplicitAbcTowerBounds

public section

namespace ArithmeticCore.EffectiveTranscendence.TowerBounds4
open StatementData

theorem le_tower2 : ∀ (h y : ℕ), y ≤ expTower h y
  | 0, _ => le_rfl
  | h + 1, y => (le_tower2 h y).trans Nat.lt_two_pow_self.le

theorem tower_mono : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → expTower h y ≤ expTower h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (tower_mono h hyz)

theorem tower_lt_tower_succ : ∀ (h y : ℕ), expTower h y < expTower h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (tower_lt_tower_succ h y)

theorem tower_tower_eq_tower_add (k y : ℕ) : ∀ h, expTower h (expTower k y) = expTower (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (tower_tower_eq_tower_add k y h)

theorem two_mul_tower_le_tower_succ (h y : ℕ) : 2 * expTower (h + 1) y ≤ expTower (h + 1) (y + 1) := by
  change 2 * 2 ^ expTower h y ≤ 2 ^ expTower h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (tower_lt_tower_succ h y)

theorem tower_mul_self_le_tower_succ (h y : ℕ) : expTower (h + 2) y * expTower (h + 2) y ≤ expTower (h + 2) (y + 1) := by
  change 2 ^ expTower (h + 1) y * 2 ^ expTower (h + 1) y ≤ 2 ^ expTower (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (two_mul_tower_le_tower_succ h y)

variable {h h' y y' z a b n : ℕ}

theorem le_tower_of_le (hn : n ≤ y) : n ≤ expTower h y := hn.trans (le_tower2 h y)

theorem le_tower_of_height_and_base_le (ha : a ≤ expTower h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ expTower h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (tower_mono h hyz)).trans ?_
  rw [Nat.add_comm, ← tower_tower_eq_tower_add]
  exact le_tower2 k _

theorem succ_le_tower_of_succ_le (ha : a ≤ expTower h y) (hyz : y + 1 ≤ z) : a + 1 ≤ expTower h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (tower_lt_tower_succ h y))).trans (tower_mono h hyz)

theorem add_le_tower (ha : a ≤ expTower (h + 1) y) (hb : b ≤ expTower (h + 1) y') (hyz : y + 1 ≤ z)
    (hSuccLe8 : y' + 1 ≤ z) : a + b ≤ expTower (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (tower_mono (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (tower_mono (h + 1) (show y' ≤ w by omega))
  have := two_mul_tower_le_tower_succ h w
  omega

theorem mul_le_tower (ha : a ≤ expTower (h + 2) y) (hb : b ≤ expTower (h + 2) y') (hyz : y + 1 ≤ z)
    (hSuccLe8 : y' + 1 ≤ z) : a * b ≤ expTower (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (tower_mono (h + 2) (show y ≤ w by omega)))
    (hb.trans (tower_mono (h + 2) (show y' ≤ w by omega)))).trans (tower_mul_self_le_tower_succ h w)

theorem two_pow_le_tower_succ (ha : a ≤ expTower h y) : 2 ^ a ≤ expTower (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end ArithmeticCore.EffectiveTranscendence.TowerBounds4

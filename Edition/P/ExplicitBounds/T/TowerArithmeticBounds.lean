/- Reading edition
Shows expTower h y is monotone in y and satisfies expTower h y + c <= expTower h (y + c).
Defines TowerBelow h y c a (a <= 2^2^expTower h (y+c)), proves closure under +, *, ^, 2^.,
level raising, and shift absorption, and bounds iteratedQuadraticStep S N + 1 <= (N+1)^2^S.
-/

import P.AdditionalResults.T.TowerBoundAbcStatements
import P.Arithmetic.S.ScaledCongruenceVanishingCriteria
import P.Arithmetic.I.IteratedQuadraticGrowthParameters

namespace ArithmeticCore.E
open HeightElimination StatementData

namespace TowerArith

theorem tower_add_le_tower_add_input (h y c : ℕ) : expTower h y + c ≤ expTower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ expTower h y := Nat.two_pow_pos _
    rw [expTower, pow_add]
    nlinarith

theorem tower_mono_input (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : expTower h y ≤ expTower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_le_tower_add_input h y c)

theorem le_tower (h y : ℕ) : y ≤ expTower h y := by
  simpa using (Nat.le_add_left y _).trans (tower_add_le_tower_add_input h 0 y)

def TowerBelow (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ expTower h (y + c)

variable {h y c c' a b : ℕ}

theorem TowerBelow.mono (ha : TowerBelow h y c a) (hc : c ≤ c') : TowerBelow h y c' a :=
  ha.trans (tower_mono_input (h + 2) (Nat.add_le_add_left hc y))
theorem TowerBelow.of_le_value (ha : TowerBelow h y c a) (hb : b ≤ a) : TowerBelow h y c b := hb.trans ha
theorem tower_bound_of_le_two_pow (ha : a ≤ 2 ^ (y + c)) : TowerBelow h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_tower (h + 1) _))
theorem tower_bound_of_le_two_pow_twenty (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : TowerBelow h y 0 a :=
  tower_bound_of_le_two_pow (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem TowerBelow.pow (ha : TowerBelow h y c a) (e : ℕ) : TowerBelow h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower_add_le_tower_add_input h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem TowerBelow.mul (ha : TowerBelow h y c a) (hb : TowerBelow h y c' b) : TowerBelow h y (max c c' + 2) (a * b) :=
  (TowerBelow.pow (a := 2 ^ 2 ^ expTower h (y + max c c')) le_rfl 2).of_le_value
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem TowerBelow.add (ha : TowerBelow h y c a) (hb : TowerBelow h y c' b) : TowerBelow h y (max c c' + 2) (a + b) := by
  refine (TowerBelow.pow (a := 2 ^ 2 ^ expTower h (y + max c c')) le_rfl 2).of_le_value
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem TowerBelow.exp (ha : TowerBelow h y c a) : TowerBelow (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem TowerBelow.up (ha : TowerBelow h y c a) : TowerBelow (h + 1) y c a := ha.exp.of_le_value Nat.lt_two_pow_self.le
theorem TowerBelow.pow_lower (ha : TowerBelow (h + 1) y c a) (hb : TowerBelow h y c' b) : TowerBelow (h + 1) y (max c c' + 2) (a ^ b) :=
  (TowerBelow.mul (a := 2 ^ 2 ^ expTower h (y + c)) le_rfl hb).exp.of_le_value
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem TowerBelow.absorb_shift (ha : TowerBelow h y c a) : TowerBelow h (y + c) 0 a := ha
theorem TowerBelow.restore_shift (ha : TowerBelow h (y + c) c' a) : TowerBelow h y (c + c') a := by
  rwa [TowerBelow, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : TowerBelow h y 0 k)
include hy hk

omit hy hk

theorem iterated_quadratic_step_add_one_le (S N : ℕ) : GrowthParameters.iteratedQuadraticStep S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [GrowthParameters.iteratedQuadraticStep]
  | succ S ih =>
    rw [GrowthParameters.iteratedQuadraticStep, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [GrowthParameters.quadraticStep, GrowthParameters.iteratedQuadraticStep]
    nlinarith

end TowerArith
open TowerArith

end ArithmeticCore.E

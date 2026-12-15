/- Reading edition
Proves that increasing a tower input absorbs additive increments and develops shifted
tower bounds for sums, products and natural powers.
-/

import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.D.DegreeDependentCoefficientScaling
import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.P.PowerFourGrowthOffsets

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

theorem tower_mono6 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : expTower h y ≤ expTower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_le_tower_add_input h y c)

theorem le_tower (h y : ℕ) : y ≤ expTower h y := by
  simpa using (Nat.le_add_left y _).trans (tower_add_le_tower_add_input h 0 y)

def ImportedBelow (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ expTower h (y + c)

variable {h y c c' a b : ℕ}

theorem ImportedBelow.mono (ha : ImportedBelow h y c a) (hc : c ≤ c') : ImportedBelow h y c' a :=
  ha.trans (tower_mono6 (h + 2) (Nat.add_le_add_left hc y))
theorem ImportedBelow.of_le2 (ha : ImportedBelow h y c a) (hb : b ≤ a) : ImportedBelow h y c b := hb.trans ha
theorem tower_bound_of_le_two_pow (ha : a ≤ 2 ^ (y + c)) : ImportedBelow h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_tower (h + 1) _))
theorem tower_bound_of_le_two_pow_twenty (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : ImportedBelow h y 0 a :=
  tower_bound_of_le_two_pow (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem ImportedBelow.pow (ha : ImportedBelow h y c a) (e : ℕ) : ImportedBelow h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_
      (Nat.pow_le_pow_right two_pos (tower_add_le_tower_add_input h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem ImportedBelow.mul (ha : ImportedBelow h y c a) (hb : ImportedBelow h y c' b) : ImportedBelow h y (max c c' + 2) (a * b) :=
  (ImportedBelow.pow (a := 2 ^ 2 ^ expTower h (y + max c c')) le_rfl 2).of_le2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem ImportedBelow.add (ha : ImportedBelow h y c a) (hb : ImportedBelow h y c' b) :
    ImportedBelow h y (max c c' + 2) (a + b) := by
  refine (ImportedBelow.pow (a := 2 ^ 2 ^ expTower h (y + max c c')) le_rfl 2).of_le2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem ImportedBelow.absorb_shift (ha : ImportedBelow h y c a) : ImportedBelow h (y + c) 0 a := ha

variable (hy : 20 ≤ y) {k : ℕ} (hk : ImportedBelow h y 0 k)
include hy hk

omit hy hk

end TowerArith
open TowerArith

end ArithmeticCore.E

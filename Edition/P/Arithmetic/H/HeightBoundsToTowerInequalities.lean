/- Reading edition
Converts a degree one height bound with constant below the second tower into a natural
number inequality using the third tower at the next argument.
-/

import P.Arithmetic.E.ExplicitAbcReductionChain
import P.Arithmetic.H.HeightToNaturalInequalityTowerReduction

namespace ArithmeticCore.HasUniformCoordinateApproximation
open StatementData

theorem height_to_natural_inequality_reduction : HeightToNaturalInequalityReduction := by
  intro n A x hA h
  refine TowerConstants2.naturalInequality_mono ?_ (E.AdmissibleBounds.threshold_reduction n A h)
  have h₁ : expTower 1 x + 1 ≤ expTower 1 (x + 1) := E.TowerArith.tower_add_le_tower_add_input 1 x 1
  have h₂ : 2 * expTower 2 x ≤ expTower 2 (x + 1) :=
    calc 2 * expTower 2 x = 2 ^ (expTower 1 x + 1) := by rw [pow_succ, mul_comm]; rfl
      _ ≤ 2 ^ expTower 1 (x + 1) := Nat.pow_le_pow_right two_pos h₁
  have h₃ : 3 ^ A ≤ expTower 3 (x + 1) :=
    calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ expTower 2 (x + 1) := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans h₂)
  exact_mod_cast h₃

end ArithmeticCore.HasUniformCoordinateApproximation

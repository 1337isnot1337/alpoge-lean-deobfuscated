/- Reading edition
Uses monotonicity of the natural number inequality and tower growth estimates to convert a
degree-one height–conductor bound into a fourth-level tower bound.
-/

import P.Arithmetic.T.TowerBoundReductionStatements
import P.Arithmetic.E.EffectiveAbcReductionAssembly
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants

namespace ArithmeticCore.TowerConstants2
open StatementData

theorem naturalInequality_mono {ε K K' : ℝ} (hK : K ≤ K') (h : AbcInequalityAt ε K) : AbcInequalityAt ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem twice_tower_three_le_succ (x : ℕ) : 2 * expTower 3 x ≤ expTower 3 (x + 1) := by
  have h : expTower 2 x + 1 ≤ expTower 2 (x + 1) := E.TowerArith.tower_add_le_tower_add_input 2 x 1
  calc 2 * expTower 3 x = 2 ^ (expTower 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ expTower 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = expTower 3 (x + 1) := rfl

theorem three_pow_le_tower_four_of_lt {A x : ℕ} (hA : A < expTower 3 x) : 3 ^ A ≤ expTower 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ expTower 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (twice_tower_three_le_succ x))
    _ = expTower 4 (x + 1) := rfl

theorem height_to_natural_inequality_reduction : HeightToNaturalInequalityReduction := by
  intro n A x hA h
  refine naturalInequality_mono ?_ (E.AdmissibleBounds.threshold_reduction n A h)
  exact_mod_cast three_pow_le_tower_four_of_lt hA

end ArithmeticCore.TowerConstants2

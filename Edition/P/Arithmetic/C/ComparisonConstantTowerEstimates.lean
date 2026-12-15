/- Reading edition
Shows how to absorb offsets and ordinary exponential bounds into tower estimates and
bounds the comparison constant under explicit size hypotheses.
-/

import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.Arithmetic.S.SquaredLiftedTowerBound
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection
import P.Elimination.W.WittEliminationBoundsAndStatements
import P.Arithmetic.L.LiftedCardinalitiesAndTowerPowers

namespace ArithmeticCore.HasUniformCoordinateApproximation
open E HeightElimination E.TowerArith PolynomialElimination
open TowerConstants2 (imported_below_pow_of_le_two_pow)

theorem below_absorb_offset {y c y' a : ℕ} (h : ImportedBelow 0 y c a) (le : y + c ≤ y') : ImportedBelow 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem imported_below_of_le_two_pow_of_le {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : ImportedBelow 0 y 0 a :=
  tower_bound_of_le_two_pow (h.trans (Nat.pow_le_pow_right two_pos le))

theorem comparison_constant_below {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : ImportedBelow 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : ImportedBelow 0 y 0 K) :
        ImportedBelow 0 (y + 3 * i + 100) 0 (UniformDimensionBounds.importedComparisonConstant (a ^ 2) a K) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : ImportedBelow 0 y 0 (a ^ 2) := imported_below_of_le_two_pow_of_le ha hi
  have A : ImportedBelow 0 y 0 a := b.of_le2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := imported_below_pow_of_le_two_pow
    (((imported_below_pow_of_le_two_pow (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (imported_below_pow_of_le_two_pow E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, ImportedBelow 0 y c z → c ≤ 30 → ImportedBelow 0 (y + 2 * i + 30) 0 z :=
      fun h hc => below_absorb_offset h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (below_absorb_offset H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := imported_below_pow_of_le_two_pow Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact below_absorb_offset ((((below_absorb_offset X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (below_absorb_offset Z (by omega))).add
    (below_absorb_offset (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end ArithmeticCore.HasUniformCoordinateApproximation

/- Reading edition
Builds tower-constant growth certificates for identity, shifts, powers, factorial and
nested counting functions, concluding that the scaled growth parameter is bounded by an
Ackermann function at level ten.
-/

import P.AbelianHeights.A.AckermannConstantBoundStatementsPart2
import P.Periods.A.AckermannTowerComputableBounds

namespace ArithmeticCore.AbelianHeights2

open PeriodLatticeRealization

private theorem tower_id : TowerConstants2 id 0 fun g : ℕ => g :=
  .towerConstants_zero2 .id fun _ => le_rfl

private theorem tower_add_const {c : ℕ} (hc : c ≤ 99) : TowerConstants2 id 1 fun g : ℕ => g + c :=
  tower_id.add (.const hc)

private theorem tower_const_pow {c : ℕ} (hc : c ≤ 99) : TowerConstants2 id 1 fun g : ℕ => c ^ g :=
  (TowerConstants2.const hc).pow tower_id

private theorem tower_factorial_term : TowerConstants2 id 3 reductionConstant :=
  show TowerConstants2 id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((TowerConstants2.const (c := 2) (by decide)).pow (tower_add_const (by decide))).mul
      (tower_add_const (by decide)).factorial2

private theorem tower_grid_count : TowerConstants2 id 4 fun g => relationDegree2 g 2 :=
  show TowerConstants2 id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((tower_add_const (by decide)).mono (by decide)).mul
      (((tower_add_const (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (tower_id.mono (by decide)))

private theorem tower_nested_count : TowerConstants2 id 9 fun g => projectionBoundConstant g 2 := by
  have e := tower_grid_count
  have p : TowerConstants2 id 5 fun g => (g + 2) ^ relationDegree2 g 2 :=
    ((tower_add_const (by decide)).mono (by decide)).pow e
  have q : TowerConstants2 id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (tower_const_pow (by decide)).mul (tower_const_pow (by decide))
  change TowerConstants2 id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ relationDegree2 g 2 *
    ((g + 2) ^ relationDegree2 g 2 + relationDegree2 g 2)) + relationDegree2 g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem tower_twice_factorial_period : TowerConstants2 id 12 twiceFactorialPeriodBound :=
  show TowerConstants2 id 12 fun g => 2 * ((4 ^ g + 1) * projectionBoundConstant g 2).factorial from
    (TowerConstants2.const (by decide)).mul
      (((((tower_const_pow (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        tower_nested_count).factorial2)

private theorem tower_scaled_growth : TowerConstants2 id 13 levelBound5 :=
  show TowerConstants2 id 13 fun g => reductionConstant g * twiceFactorialPeriodBound g from
    (tower_factorial_term.mono (by decide)).mul tower_twice_factorial_period

theorem scaled_growth_le_ackermann : scaledGrowthAckBound := fun g =>
  (tower_scaled_growth.le_ack_of_towerConstants (by decide) g).trans (ack_mono_left _ (by decide))

end ArithmeticCore.AbelianHeights2

/- Reading edition
Shows the theta relation counting bound is a tower-controlled function of g + M and hence
dominated by the level-ten Ackermann-style bound.
-/

import P.AbelianHeights.A.AckermannConstantBoundStatementsPart2
import P.Periods.A.AckermannTowerComputableBounds

namespace ArithmeticCore.AbelianHeights2

open _root_.PeriodLatticeRealization

private theorem counting_bound_tower :
    TowerConstants2 (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => thetaRelationCountingBound p.1 p.2 := by
  have hx : TowerConstants2 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .towerConstants_zero2 .fst fun _ => le_self_add
  have hy : TowerConstants2 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .towerConstants_zero2 .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have hyPow2 := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul hyPow2
  have haPow := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul haPow
  have n := (hy.mono (by decide)).mul b
  have tg := (TowerConstants2.const (c := 2) (by decide)).mul hx
  have hyPow := (hy.mono (by decide)).pow tg
  have hnPow := n.pow (.const (c := 2) (by decide))
  have d := (TowerConstants2.const (c := 2) (by decide)).mul hnPow
  have e := (TowerConstants2.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := haPow.pow (hyPow.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem counting_bound_le_ack : relationCountAckBound := fun g M =>
  (counting_bound_tower.le_ack_of_towerConstants (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end ArithmeticCore.AbelianHeights2

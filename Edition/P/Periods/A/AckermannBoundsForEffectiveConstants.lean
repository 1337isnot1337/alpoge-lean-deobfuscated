/- Reading edition
Shows that the effective level, dimension, and separation constants are computable and
dominated by an Ackermann-type tower, tracking how each composition increases the tower
index.
-/

import P.Periods.E.ExplicitLevelEightBounds
import P.Periods.A.AckermannTowerComputableBounds

namespace PeriodLatticeRealization

open HeightConstants

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem TowerConstants2.towerConstants_bound_functions (hx : TowerConstants2 s i x) : (TowerConstants2 s (i + 4) fun a => thetaLevelBound (x a)) ∧
    (TowerConstants2 s (i + 8) fun a => algebraic_dependence_degree (x a)) ∧ TowerConstants2 s (i + 14) fun a => dependenceHeightBound (x a) := by
  unfold thetaLevelBound reductionConstant dependenceHeightBound relationMonomialCountBound algebraic_dependence_degree
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply TowerConstants2.add | apply TowerConstants2.mul | apply TowerConstants2.pow | apply TowerConstants2.factorial2

private theorem TowerConstants2.bound_at_level_add_twenty (hx : TowerConstants2 s i x) (hy : TowerConstants2 s i y) :
    TowerConstants2 s (i + 20) fun a => towerConstants_binary (x a) (y a) := by
  unfold PeriodLatticeRealization.towerConstants_binary factorialPowerBound
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply TowerConstants2.add | apply TowerConstants2.mul | apply TowerConstants2.pow | apply TowerConstants2.factorial2

private theorem TowerConstants2.bound_at_level_add_twenty_five (hx : TowerConstants2 s i x) (hy : TowerConstants2 s i y) :
    TowerConstants2 s (i + 25) fun a => combinedSeparationBound (x a) (y a) := by
  unfold PeriodLatticeRealization.combinedSeparationBound combinedSystemBound
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.bound_at_level_add_twenty hy).mono (by omega)
    | with_reducible first | apply TowerConstants2.add | apply TowerConstants2.mul | apply TowerConstants2.pow

theorem thetaLevelBound_tower : TowerConstants2 id 4 thetaLevelBound := (TowerConstants2.towerConstants_zero2 .id fun _ => le_rfl).towerConstants_bound_functions.1

theorem separationFactorialBound_tower : TowerConstants2 (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => separationFactorialBound p.1 p.2 := by
  have hx : TowerConstants2 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .towerConstants_zero2 .fst fun _ => le_self_add
  have hy : TowerConstants2 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .towerConstants_zero2 .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.bound_at_level_add_twenty_five hy).towerConstants_bound_functions
  unfold separationFactorialBound levelEightDegreeBound
  generalize combinedSeparationBound = B, algebraic_dependence_degree = u, dependenceHeightBound = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply TowerConstants2.add | apply TowerConstants2.mul | apply TowerConstants2.pow | apply TowerConstants2.factorial2

end PeriodLatticeRealization

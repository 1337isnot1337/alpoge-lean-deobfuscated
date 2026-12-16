/- Reading edition
Under the numerical window bounds, compare a lifted level with its successor.
Transport their order and the symmetry of their sum to any common depth n ≥ j + 1.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework
import P.PrimeCoordinates.L.LiftMonotonicityAndMatrixShifts
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.RowInterpolation

namespace successiveLevelComparison
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ}

theorem adjacent_level_box_properties (h : WindowParams p η l) (L : OrderedLevels D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ EquivariantPolarFamily (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := GrowthActionCompatibility.Lift.box (O := O) h hG hG' (O.lift_up_zero h hG)
  exact ⟨(O.lift_up_zero h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.symmetric2,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end successiveLevelComparison

theorem adjacent_level_order : successiveLevelComparison := by
  intro p _ _ hPrimeAux n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, symmetric2, flat⟩ := successiveLevelComparison.adjacent_level_box_properties h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (up_up j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨le_up_of_le hj' le, ?_, ?_⟩
  · exact symmetric_up2 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' symmetric2
  · exact le_up_of_le (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end ArithmeticCore.E.PrimeLifting

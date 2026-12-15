/- Reading edition
Constructs an injective additive map on Legendre curve points induced by a field
homomorphism and verifies its action on affine coordinates.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.W.WeierstrassCoordinatePointMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C

open WeierstrassCurve.Affine CyclicIsogenyBounds.C.CoordinateMaps2

theorem exists_injective_legendre_point_map : CyclicIsogenyBounds.C.PointMapInjective := by
  intro baseField TargetField _ _ _ _ _ φ l
  have hW : (CellSide l).toAffine.map φ = (CellSide (φ l)).toAffine := by
    ext <;> simp [CellSide, alpha_vanishes_on_grade_two]
  have hNonsingMap : ∀ x y : baseField, (CellSide l).toAffine.Nonsingular x y →
      (CellSide (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((CellSide l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : baseField, (fun _ y => φ y) x ((CellSide l).toAffine.negY x y) =
      (CellSide (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((CellSide l).toAffine.map_negY φ x y).symm
  have hEquationMap : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 : baseField, (CellSide l).toAffine.Equation x1 theta_mem_projective_cone →
      (CellSide l).toAffine.Equation scaled_C_zero_add_beta_le_C_zero_aux y2 → ¬(x1 = scaled_C_zero_add_beta_le_C_zero_aux ∧ theta_mem_projective_cone = (CellSide l).toAffine.negY scaled_C_zero_add_beta_le_C_zero_aux y2) →
      (CellSide (φ l)).toAffine.slope (φ x1) (φ scaled_C_zero_add_beta_le_C_zero_aux) ((fun _ y => φ y) x1 theta_mem_projective_cone) ((fun _ y => φ y) scaled_C_zero_add_beta_le_C_zero_aux y2) =
        φ ((CellSide l).toAffine.slope x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2) := by
    intro x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 _ _ _
    rw [← hW]
    exact (CellSide l).toAffine.map_slope φ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2
  have hAddX : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux t : baseField, φ ((CellSide l).toAffine.addX x1 scaled_C_zero_add_beta_le_C_zero_aux t) =
      (CellSide (φ l)).toAffine.addX (φ x1) (φ scaled_C_zero_add_beta_le_C_zero_aux) (φ t) := by
    intro x1 scaled_C_zero_add_beta_le_C_zero_aux t
    rw [← hW]
    exact ((CellSide l).toAffine.map_addX φ x1 scaled_C_zero_add_beta_le_C_zero_aux t).symm
  have hAddY : ∀ x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t : baseField,
      (fun _ y => φ y) ((CellSide l).toAffine.addX x1 scaled_C_zero_add_beta_le_C_zero_aux t) ((CellSide l).toAffine.addY x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t) =
        (CellSide (φ l)).toAffine.addY (φ x1) (φ scaled_C_zero_add_beta_le_C_zero_aux) ((fun _ y => φ y) x1 theta_mem_projective_cone) (φ t) := by
    intro x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t
    rw [← hW]
    exact ((CellSide l).toAffine.map_addY φ x1 theta_mem_projective_cone scaled_C_zero_add_beta_le_C_zero_aux t).symm
  have hInj13 : ∀ x : baseField, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (mapConstraint φ (fun _ y => φ y) hNonsingMap)
      (mapPoint_add φ (fun _ y => φ y) φ hNonsingMap hneg φ.injective hInj13 hEquationMap hAddX hAddY),
    mapPoint_injective φ (fun _ y => φ y) hNonsingMap φ.injective hInj13, fun x y h => ⟨hNonsingMap x y h, rfl⟩⟩

end CyclicIsogenyBounds.C

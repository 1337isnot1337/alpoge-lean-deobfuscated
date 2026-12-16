/- Reading edition
Bounds the auxiliary grade functions by explicit linear-approach growth estimates and
assembles the good reduction bound statement from imported inputs.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
import P.UniformPoints.S.SectionDefectClosureProperties
set_option autoImplicit false

namespace UniformPoints2.DefectProjection.Y
open UniformPoints2.W UniformPoints2.EffectiveAlgebraicCharts.W

theorem isLinearApproach_aux (s : ℕ) : Control 7 300 s (defectProjectionInnerBound s) := by
  have u : Control 7 189 s (ImportedFramework.U 9 s) := uniform_bound_le_ack_iterate 9 s
  have d : Control 7 190 s (ImportedFramework.U 9 s * ImportedFramework.U 9 s) := .mul u u
  have a : Control 7 193 s (2 * (ImportedFramework.U 9 s * ImportedFramework.U 9 s + 1) ^ s) := .mul .discriminant_estimates_le_bound (.pow (.succ_of_scale_by_q d) .pairSub)
  have b : Control 7 193 s (s * (ImportedFramework.U 9 s * ImportedFramework.U 9 s)) := (Control.mul .pairSub d).mono
  have c : Control 7 194 s (2 * s) := .mul .discriminant_estimates_le_bound .pairSub
  exact (Control.map_mem2 (uniform_bound_le_ack_iterate 1 _) (.succ_of_scale_by_q (.add (.add a b) c))).mono
theorem grade_bound_le (s : ℕ) : defectProjectionBound s ≤ ackIterate 7 (100 ^ 3) s := by
  have a : Control 7 900 s (ImportedFramework.U 10 (defectProjectionInnerBound s)) := (Control.map_mem2 (uniform_bound_le_ack_iterate 10 _) (isLinearApproach_aux s)).mono
  have b : Control 7 900 s (ImportedFramework.U 9 (defectProjectionInnerBound s)) := (Control.map_mem2 (uniform_bound_le_ack_iterate 9 _) (isLinearApproach_aux s)).mono
  have c : Control 7 901 s (ImportedFramework.U 27 (defectProjectionInnerBound s)) := (Control.map_mem2 (uniform_bound_le_ack_iterate 27 _) (isLinearApproach_aux s)).mono
  exact (Control.map_mem2 (uniform_bound_le_ack_iterate 1 _) (.succ_of_scale_by_q (.add c (.mul a b)))).mono

theorem defect_projection_of_polynomial_closure (right_base_of_compatible_forms : ImportedFramework.polynomialClosureProperties) (hEquivExt : ImportedFramework.equivalenceExtension) (hFiberBounds2 : ImportedFramework.fiberIdealAndSubspaceBounds) : UniformPoints2.Y.MinimalPrimeBoundedPoints :=
  ⟨defectProjectionBound, grade_bound_le, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => reduction_main right_base_of_compatible_forms hEquivExt hFiberBounds2 S κ c h hq⟩
end UniformPoints2.DefectProjection.Y

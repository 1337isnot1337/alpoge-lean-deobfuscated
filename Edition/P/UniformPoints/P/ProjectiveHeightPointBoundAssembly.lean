/- Reading edition
Combines uniform estimates with an imported projective level bound to derive the uniform,
Lang, and counting statements for points.
-/

import P.UniformPoints.U.UniformLangAndCountingAssembly
import P.UniformPoints.E.ExceptionalOrBoundedSpecialization
import P.Arithmetic.L.LogarithmicBoundsFromUniformPoints
set_option autoImplicit false
namespace UniformPoints2.PointBoundAssembly
theorem projective_bound_reduction : UniformPoints2.Y.HeightDichotomyFromRecursion := UniformPoints2.EffectiveHeightBounds.Y.specialization_height_dichotomy UniformBounds2.Top.analytic_frame_coordinates2 UniformBounds2.Top.adapted_basis_properties UniformBounds2.Top.dense_period_subspace_is_top3
theorem points2 : UniformPoints2.PointBounds2.Uniform3 ∧ UniformPoints2.PointBounds2.Lang2 ∧ UniformPoints2.PointBounds2.Count2 := uniform_lang_and_count_bounds (projective_bound_reduction ratio_generation_certificate ArithmeticCore.ProjectiveHeights2.importedProjectiveLevelBound)
end UniformPoints2.PointBoundAssembly

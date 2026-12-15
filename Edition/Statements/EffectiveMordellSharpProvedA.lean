/- Reading edition
The special case pairs a bound for smooth plane curves with the superelliptic bound.
-/

import Statements.EffectiveMordellSharp
import P.Arithmetic.I.ImportedPlaneCurveHeightTheoremPart2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Applications5

theorem source_eq2 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht := rfl
theorem evaluation_eq : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.ArithmeticCore.D.ProjectiveSmoothnessCondition := rfl
theorem statement_eq : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.ArithmeticCore.D.SuperellipticDegreeCondition := rfl
theorem statement_eq_root : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.ArithmeticCore.D.multivariateCoeffHeightSum := rfl
theorem source_type_eq : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.ArithmeticCore.D.univariateCoeffHeightSum := rfl
theorem source_term_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.ArithmeticCore.EffectiveMordell2.sourceSuperelliptic := rfl
theorem source_curve_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.ArithmeticCore.EffectiveMordell2.sourceSmoothPlane := rfl

theorem target_matches : EffectiveMordellSharp.Special = (_root_.ArithmeticCore.EffectiveMordell2.sourceSmoothPlane ∧ _root_.ArithmeticCore.EffectiveMordell2.sourceSuperelliptic) := rfl

theorem published_result : EffectiveMordellSharp.Special := Eq.mpr target_matches (⟨_root_.ArithmeticCore.EffectiveMordell2.smooth_plane_ratio_height_bound, _root_.ArithmeticCore.EffectiveMordell2.superelliptic_parameter_height_bound⟩ : _root_.ArithmeticCore.EffectiveMordell2.sourceSmoothPlane ∧ _root_.ArithmeticCore.EffectiveMordell2.sourceSuperelliptic)

end Applications5

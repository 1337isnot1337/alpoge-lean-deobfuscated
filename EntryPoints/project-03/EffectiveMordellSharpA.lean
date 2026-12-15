import Statements.EffectiveMordellSharp
import P.Arithmetic.I.ImportedPlaneCurveHeightTheoremPart2

/-!
The special case pairs a bound for smooth plane curves with the superelliptic bound.

Source · project-03 · Statements.EffectiveMordellSharpProvedA · lines 1–22
-/

namespace ReadingEdition.EffectiveMordellSharpAAdapter

open ArithmeticCore.EffectiveMordell2 (sourceSuperelliptic sourceSmoothPlane)
open ArithmeticCore.EffectiveMordell2 renaming
  smooth_plane_ratio_height_bound → smoothPlaneProof,
  superelliptic_parameter_height_bound → superellipticProof
open StatementData renaming
  ht → sourceAbsoluteLogHeight
open ArithmeticCore.D renaming
  ProjectiveSmoothnessCondition → sourceSmooth,
  SuperellipticDegreeCondition → sourceSuperellipticCondition,
  multivariateCoeffHeightSum → sourceHP,
  univariateCoeffHeightSum → sourceHU

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem sourceAbsoluteLogHeight_eq : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @sourceAbsoluteLogHeight := rfl
theorem sourceSmooth_eq : @EffectiveMordellSharp.Arithmetic.D.Smooth = @sourceSmooth := rfl
theorem sourceSuperellipticCondition_eq : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @sourceSuperellipticCondition := rfl
theorem sourceHP_eq : @EffectiveMordellSharp.Arithmetic.D.hP = @sourceHP := rfl
theorem sourceHU_eq : @EffectiveMordellSharp.Arithmetic.D.hU = @sourceHU := rfl
theorem sourceSuperelliptic_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @sourceSuperelliptic := rfl
theorem sourceSmoothPlane_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @sourceSmoothPlane := rfl

theorem target_eq : EffectiveMordellSharp.Special = (sourceSmoothPlane ∧ sourceSuperelliptic) := rfl

theorem specialMordell : EffectiveMordellSharp.Special := Eq.mpr target_eq (⟨smoothPlaneProof, superellipticProof⟩ : sourceSmoothPlane ∧ sourceSuperelliptic)

end ReadingEdition.EffectiveMordellSharpAAdapter

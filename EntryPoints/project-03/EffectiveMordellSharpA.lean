import Statements.EffectiveMordellSharp
import P.M87023

/-!
The special case pairs a bound for smooth plane curves with the superelliptic bound.

Source · project-03 · Statements.EffectiveMordellSharpProvedA · lines 1–22
-/

namespace ReadingEdition.EffectiveMordellSharpAAdapter

open w439130.w180618 renaming
  w205797 → smoothPlaneProof,
  w604577 → superellipticProof,
  w443143 → sourceSuperelliptic,
  w906751 → sourceSmoothPlane
open w351061 renaming
  ht → sourceAbsoluteLogHeight
open w439130.D renaming
  v374654 → sourceSmooth,
  w732003 → sourceSuperellipticCondition,
  v088786 → sourceHP,
  v074802 → sourceHU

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

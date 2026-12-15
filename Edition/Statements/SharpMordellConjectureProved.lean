/- Reading edition
The proof combines eight equivalences that identify the public groups of sharp Mordell
assertions with the types of the imported theorems. It assembles all twenty-six imported
proofs in the required conjunction order and transports them through the resulting
equivalence.
-/

import Statements.SharpMordellConjectureDefinitions
import P.Curves.A.AckermannConductorAndMordellBounds
import P.Curves.M.MordellTowerBoundInstance
import P.GeometricBounds.T.TwoStepMordellConeBound
import P.GeometricBounds.T.ThreeStepMordellConeCorollaries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SharpMordellConjecture2

theorem target_matches : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellExplicitAckermann) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellAllWithAckermann)) ∧
    ((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedPsiExists) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellAll) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedFiniteBad)) ∧
    ((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedComplete) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedComparable) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedPsiOfOne) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellAllWithNestedBound)) ∧
    ((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedDiscIsPsi) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellDiscWithNestedBound) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedDiscsOfWeil) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedDiscHeightIsGLB)) ∧
    ((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellWithAckermann) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedDiscMordellWithAckermann) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedHeightAckermannBounds) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedCanonicalAckermannBounds) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedDivisorAckermannBounds)) ∧
    ((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedWeilOfDiscs) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedPsiFibre) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordell)) ∧
    ((type_of% @_root_.ArithmeticCore.SmoothCurveData.importedPointedHeight) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedDivisorForms) ∧
      (type_of% @_root_.ArithmeticCore.SmoothCurveData.importedSplittingProperties)) ∧
    ((type_of% @_root_.ArithmeticCore.MilnorWood2.importedPointHeightDiagonal) ∧
      (type_of% @_root_.ArithmeticCore.MilnorWood2.importedPairHeightDiagonal))) :=
  and_congr SharpMordellBridge.explicitInequalities_iff_imported
    (and_congr SharpMordellBridge.sharpInequality_iff_imported
    (and_congr SharpMordellBridge.comparisons_iff_imported
    (and_congr SharpMordellBridge.explicitConstantsForm_iff_imported
    (and_congr SharpMordellBridge.ackermannBoundsIff
    (and_congr SharpMordellBridge.auxiliaryInequalities_iff_imported
    (and_congr SharpMordellBridge.families_iff_imported
    SharpMordellBridge.rings_iff_imported))))))

theorem published_result : SharpMordellConjecture.Statement :=
  target_matches.mpr ⟨⟨@_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellExplicitAckermann, @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellAllWithAckermann⟩,
    ⟨@_root_.ArithmeticCore.SmoothCurveData.importedPsiExists, @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellAll, @_root_.ArithmeticCore.SmoothCurveData.importedFiniteBad⟩,
    ⟨@_root_.ArithmeticCore.SmoothCurveData.importedComplete, @_root_.ArithmeticCore.SmoothCurveData.importedComparable, @_root_.ArithmeticCore.SmoothCurveData.importedPsiOfOne, @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellAllWithNestedBound⟩,
    ⟨@_root_.ArithmeticCore.SmoothCurveData.importedDiscIsPsi, @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellDiscWithNestedBound, @_root_.ArithmeticCore.SmoothCurveData.importedDiscsOfWeil, @_root_.ArithmeticCore.SmoothCurveData.importedDiscHeightIsGLB⟩,
    ⟨@_root_.ArithmeticCore.SmoothCurveData.importedSharpMordellWithAckermann, @_root_.ArithmeticCore.SmoothCurveData.importedDiscMordellWithAckermann, @_root_.ArithmeticCore.SmoothCurveData.importedHeightAckermannBounds, @_root_.ArithmeticCore.SmoothCurveData.importedCanonicalAckermannBounds, @_root_.ArithmeticCore.SmoothCurveData.importedDivisorAckermannBounds⟩,
    ⟨@_root_.ArithmeticCore.SmoothCurveData.importedWeilOfDiscs, @_root_.ArithmeticCore.SmoothCurveData.importedPsiFibre, @_root_.ArithmeticCore.SmoothCurveData.importedSharpMordell⟩,
    ⟨@_root_.ArithmeticCore.SmoothCurveData.importedPointedHeight, @_root_.ArithmeticCore.SmoothCurveData.importedDivisorForms, @_root_.ArithmeticCore.SmoothCurveData.importedSplittingProperties⟩,
    ⟨@_root_.ArithmeticCore.MilnorWood2.importedPointHeightDiagonal, @_root_.ArithmeticCore.MilnorWood2.importedPairHeightDiagonal⟩⟩

end SharpMordellConjecture2

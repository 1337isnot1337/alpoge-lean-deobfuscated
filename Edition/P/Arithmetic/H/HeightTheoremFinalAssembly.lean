/- Reading edition
Combines a long chain of previously stated step propositions, together with curve, degree,
transport, model and growth hypotheses, to derive the final positivity statement of the
height argument.
-/

import P.Arithmetic.H.HeightInequalityFramework

namespace ArithmeticCore.ValuedFunctionFields.Height

open Conjugation

theorem positivity_of_inputs (t1 : LaurentExpansionStep) (t2 : DerivationLiftStep) (hPoleBounds : PoleBoundsStep) (hReductionCompat : ReductionCompatStep) (h1 : JetCoeffBoundStep) (h2 : CubicSectionStep)
    (h3 : LocalUnitSectionStep) (h4 : LinearFormDegreeBoundCriterion) (h5 : SlopeBoundAxiomsStep) (hLocalHeights : LocalHeightsExistStep) (h7 : JetStepHeightBoundStep) (hHeightIter : PointHeightIncrementCriterion)
    (hNonposHeight : NonpositiveHeightStep) (hGradedFlag2 : GradedFlagStatement) (hSectionTwist : SectionTwistStep) (h12 : GlobalVolumeStep) (h13 : ShortOffDiagonalStep) (hHeightNonneg25 : HeightNonnegativityStep)
    (hSlopeGrowth : SlopeSublinearGrowthStep) (hRecurrence6 : HeightPositivityCriterion) (c : FunctionFieldInputs) (a : NormMeanDegreeAxioms) (m : ModelProperties) (f : Approximation3)
    (b : MainResults) (s : SplitModelsExist) (u : DeltaQuadraticGrowth) : HeightGrowthBounds :=
  have co := t1 c
  have ex := hLocalHeights c a s b co (h1 c m f co (t2 c) (hPoleBounds c co (t2 c))) (h3 c m f co (hReductionCompat c a m f) (h2 c m)) (h4 a)
  have fl := hGradedFlag2 c a b (h5 a) ex (hHeightIter c a b co (h4 a))
  have hAuxBound2 := hSectionTwist c a b (h5 a)
  have up := h12 u fl hAuxBound2
  have sg := hHeightNonneg25 (hNonposHeight c b u (h5 a) (h7 c a b co (h4 a))) up (h13 c a b u)
  hRecurrence6 a u up sg (hSlopeGrowth a b (h5 a) fl hAuxBound2 (h13 c a b u) sg)

end ArithmeticCore.ValuedFunctionFields.Height

/- Reading edition
Defines a reduction to submodule iteration and combines it with frame reductions, a
Wronskian criterion, and a selection reduction to establish the local statement.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

namespace ArithmeticCore.OcticBounds
open ArithmeticCore.PadicCubicGrowth

def SubmoduleIterationReduction : Prop := Choice → BoundaryValuationNonneg → BoxIntegrality → EquivalentValuationsAgree → CoreAttainsTopLevel → FlatApproximationBounds → FlatNormalizationSwapInvariant → ContractedFlatCase → SubmoduleIterationData

theorem local_of_frame_and_iteration_reductions (r : DyadicOcticApproximationBounds) (c : TranslationGivesChoice) (t : TranslationGivesSelection) (h1 : Hypotheses2 UniformTopDimension) (h2 : Hypotheses2 TopDominanceRigidity) (h3 : BoundaryValuationNonneg)
    (h4 : BoxIntegrality) (h5 : EquivalentValuationsAgree) (hPowBound44 : Hypotheses2 SegmentOutputsTransfer) (h7 : Hypotheses2 FullTransfersToFlat) (hMulLe33 : Hypotheses2 NonFullDichotomy) (hAtlasLarge : Hypotheses2 CrossPairApproximationBound)
    (hValEq61 : Hypotheses2 FlatApproximationBounds) (hApprox70 : FlatNormalizationSwapInvariant) (hAdmissible82 : Hypotheses2 ContractedFlatCase) (hThetaPowNe : Hypotheses2 SpecialPlaceSegmentExclusionAndFullBound) (g1 : TopLevelReduction) (g2 : SegmentOrFlatReduction)
    (reduce_last_normalized_ratio_eq_one : SubmoduleIterationReduction) (hWronskian4 : OcticMinorNonvanishingAndPlaceRegularity) (hLengthReduction : SpecialPlaceExclusionReduction) : NoOcticSpecialPlace2 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  hLengthReduction hWronskian4 (g2 c t h3 h4 h5 e (hPowBound44 r c t) (h7 r c t) (hMulLe33 r c t) (hAtlasLarge r c t))
    (reduce_last_normalized_ratio_eq_one c h3 h4 h5 e (hValEq61 r c t) hApprox70 (hAdmissible82 r c t)) (hThetaPowNe r c t)

end ArithmeticCore.OcticBounds

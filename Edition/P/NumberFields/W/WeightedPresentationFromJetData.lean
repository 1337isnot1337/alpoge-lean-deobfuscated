/- Reading edition
Defines a collection of arithmetic and polynomial hypotheses and combines presentation,
Taylor jet and replicated flag constructions to obtain weighted presentations.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

namespace ArithmeticCore.NumberFields

structure WeightedPresentationTheory : Prop where
  code : boundedTraceFrameStatement
  numerator7 : traceDualMultiplierStatement
  denominator : SimultaneousIntegralApproximation
  finite : boundedResidueLiftStatement
  infinite : boundedFrameDecompositionStatement
  kernel : integerKernelApproximationStatement
  jacobianMatrix : boundedPresentationReduction
  shrink2 : weightedPolynomialEstimates
  extend : translatedPresentationExtension
  value : weightedValueLiftStatement
  generators : boundedKernelGeneratorsReduction
  hPowerJet : differentLinearLiftReduction
  maximal : maximalIdealGeneratorsStatement
  base17 : localKernelGeneratorsReduction
  power : taylorVanishingReduction
  symbol : leadingJetLiftReduction
  germs : approximateJetLiftReduction
  replicateShift : exactJetLiftReduction
  construct_replicated_shift_flag : WeightedPresentationOfTaylorLifts
  presentation : shiftedPresentationReduction
  data : weightedPresentationReduction

theorem weighted_presentation_of_inputs (h : WeightedPresentationTheory) : weightedPresentationStatement :=
  h.data (h.presentation (h.jacobianMatrix h.code h.numerator7 h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.shrink2
    (h.replicateShift h.shrink2 (h.symbol h.shrink2 h.value (h.generators h.shrink2 h.value) (h.hPowerJet h.shrink2 h.value)
      (h.power (h.base17 h.maximal))) (h.germs h.shrink2))
    h.construct_replicated_shift_flag

end ArithmeticCore.NumberFields

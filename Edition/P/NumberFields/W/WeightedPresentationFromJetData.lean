/- Reading edition
Defines a collection of arithmetic and polynomial hypotheses and combines presentation,
Taylor jet and replicated flag constructions to obtain weighted presentations.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

namespace ArithmeticCore.NumberFields

structure WeightedPresentationTheory : Prop where
  code : boundedTraceFrameStatement
  auxiliaryNumerator2 : traceDualMultiplierStatement
  denominator : SimultaneousIntegralApproximation
  finite : boundedResidueLiftStatement
  infinite : boundedFrameDecompositionStatement
  kernel : integerKernelApproximationStatement
  jacobianMatrix : boundedPresentationReduction
  dual_final_assembly : weightedPolynomialEstimates
  extend : translatedPresentationExtension
  value : weightedValueLiftStatement
  generators : boundedKernelGeneratorsReduction
  not_dvd_different_of_not_mem : differentLinearLiftReduction
  maximal : maximalIdealGeneratorsStatement
  localGenerators : localKernelGeneratorsReduction
  power : taylorVanishingReduction
  symbol : leadingJetLiftReduction
  base4 : approximateJetLiftReduction
  jets : exactJetLiftReduction
  construct_replicated_shift_flag : WeightedPresentationOfTaylorLifts
  presentation : shiftedPresentationReduction
  data : weightedPresentationReduction

theorem weighted_presentation_of_inputs (h : WeightedPresentationTheory) : weightedPresentationStatement :=
  h.data (h.presentation (h.jacobianMatrix h.code h.auxiliaryNumerator2 h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.dual_final_assembly
    (h.jets h.dual_final_assembly (h.symbol h.dual_final_assembly h.value (h.generators h.dual_final_assembly h.value) (h.not_dvd_different_of_not_mem h.dual_final_assembly h.value)
      (h.power (h.localGenerators h.maximal))) (h.base4 h.dual_final_assembly))
    h.construct_replicated_shift_flag

end ArithmeticCore.NumberFields

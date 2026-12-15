/- Reading edition
Combines twenty-one separately stated reduction steps with the remaining structural inputs
to conclude the bundled core bound statement.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem core_bounds_of_reduction_steps (h1 : RationalityFactsReduction) (h2 : TraceDescentReduction) (h3 : PairingRationalReduction) (h4 : WeightNormalizationAndRestrictionReduction) (h5 : GoodSplitIndependenceReduction) (hFrame32 : NewtonRootBound)
    (h7 : PointNewtonRelationReduction) (hFrameInput7 : DiscMeanValue) (hArchReduction : ArchimedeanEvaluationBoundReduction) (hValuation15 : LocalValuationScalingReduction) (hFiniteReduction : NonarchimedeanEvaluationBoundReduction) (h12 : FiniteRadiusSetReduction)
    (h13 : WronskianCriterionReduction) (hResidue15 : ControlledApproxReduction) (hCombine14 : GrowthBasisReduction) (hFrameBound6 : GrowthPerturbationReduction) (hPlaceBound14 : ObstructionRadiiReduction) (hPrimeBound15 : ObstructionDescentReduction)
    (hAssemble4 : GrowthParametersReduction) (hCombineFrame : OpenGrowthReduction) (h21 : DeltaThresholdReduction) (c : ValuedFunctionFields.FunctionFieldInputs) (p : PlaceProperties) (v : Val.BoxEstimates)
    (n : Val.TraceRecurrenceAndAnnihilation) (q : LogMinorBounds) : FrameFacts :=
  ⟨h4 c, h5 (h1 c p) (h4 c), h7 c v n, hArchReduction v (h4 c) hFrame32 (h7 c v n) hFrameInput7, hFiniteReduction v hFrame32 (h7 c v n) (hValuation15 v),
    h21 p v (hAssemble4 v q (h3 p v (h2 v)) (hPlaceBound14 v (h4 c)) (hPrimeBound15 p (h1 c p)))
      (hCombineFrame v (h1 c p) (h4 c) (hCombine14 p (h4 c) (hValuation15 v) (h12 v (h2 v)) (h13 v) (hResidue15 v)) (hFrameBound6 v))⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

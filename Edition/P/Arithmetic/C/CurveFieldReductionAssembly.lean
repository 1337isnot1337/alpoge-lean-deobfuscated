/- Reading edition
Combines all individual reduction steps with the toolkit and uniform coordinate bounds to
prove the genus frame bound, the good family genus bound, the low degree generator, and
the strict pairing gap.
-/

import P.Arithmetic.C.CurveFieldReductionStatements

namespace ArithmeticCore.ValuedFunctionFields.Slope3

theorem point_bounds_of_inputs (h1 : GenusFrameBoundStep) (h2 : FrameDegreeDescentStep) (h3 : NondegenerateExtensionStep) (h4 : ScalarDescentOfInputs) (h5 : BoundedFibersOfScalarDescent) (hAux73 : BoundedDegreeOfScalarDescent)
    (h7 : GoodFamilyGenusStep) (hCompat83 : LowDegreeGeneratorStep) (hLast18 : GrowthOfScalarDescent) (k : GaloisBasis) (b : IntegralityCriterion) :
    GenusFrameDegreeBound ∧ GenusBoundedByGoodFamilyDegree ∧ GoodFamilyLowDegreeGenerator ∧ GenericCurveDescent :=
  have v := h3 k
  have f := h4 k v
  ⟨h1 k, h7 k b (h1 k) (h2 k) v f (h5 k f), hCompat83 k f (hAux73 k v f), hLast18 k v f⟩

end ArithmeticCore.ValuedFunctionFields.Slope3

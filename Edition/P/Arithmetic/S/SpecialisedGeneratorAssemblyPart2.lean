/- Reading edition
Derives bounds on specialised scaled generators from integral scaling estimates by
chaining previously established lemmas on regular and spanning embeddings.
-/

import P.Arithmetic.T.TraceHeightBoundPart2
import P.Arithmetic.H.HeightBoundsViaCharacteristicPolynomialsPart2
import P.Arithmetic.F.FinitePlaceTraceBoundPart2
import P.Arithmetic.C.ComplexRootAndTraceEstimatesPart2
import P.Arithmetic.T.TraceDualCoordinateRecoveryPart2
import P.Arithmetic.A.AdjoinSpanByBoundedProductsPart2
import P.Arithmetic.L.LinearProjectionOfTangentEquationsPart2
import P.Arithmetic.S.ScaledEmbeddingMonicRelationsPart2
import P.Arithmetic.A.ArchimedeanExpansionEstimatesPart2
import P.Arithmetic.D.DualityAndSpanningDataPart2
import P.Arithmetic.L.LinearPeriodBoundReductionPart2

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds

theorem specialised_generator_bounds_hold : LinearPeriodBounds := fun H =>
  linear_period_bound_reduction (extension_height_bound H trace_height_bound2) trace_height_bound2 weightedSpan2 (embedding_span_result_of_duality trace_span_reconstruction_holds)
    (archimedean_expansion_bound linear_projection_compatibility scaled_embedding_monic_relation finite_place_trace_le_one infinite_place_trace_bound)

end ArithmeticCore.PointBounds2

/- Reading edition
Combines model existence, genus zero monic models, good reduction criteria and effective
height results to prove finiteness of bad loci. Then derives the height conductor
inequality from pointed height bounds.
-/

import P.Curves.P.PointedHeightAssembly
import P.Curves.F.FiniteBadLocusAndConductorBound

namespace ArithmeticCore.SmoothCurveData

theorem importedFiniteBad : BadLocusFinite := bad_locus_finite_of_inputs curve_existence_of_inputs.2 pair_dictionary.genus_zero_monic_model pair_dictionary.pair_good_reduction_iff effective_height_results.orderValuationSubring

theorem importedSharpMordell : HeightConductorInequality := height_conductor_of_pointed importedFiniteBad importedPointedHeight

end ArithmeticCore.SmoothCurveData

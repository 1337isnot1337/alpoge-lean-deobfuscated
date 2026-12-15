/- Reading edition
Proves a reduction statement by applying a general reduction principle to the generic case
supplied by the integrality hypothesis.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions
import P.SurfaceInequalities.G.GenericReductionStalkProperties
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

theorem generic_reduction_proof : SmoothLocusFromIntegral := fun setup hint =>
  generic_reduction_proof.reduce setup hint (generic_reduction_proof.generic2 hint)

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

/- Reading edition
Combines regular system lifting, bounded specialized relations, and the relative height
model to establish the point model conclusion from a bounded monic generator.
-/

module
public import P.Arithmetic.R.RegularSystemLiftingBySpecializationPart2
public import P.Arithmetic.S.SpecializedRelationHeightBoundPart2
public import P.Arithmetic.R.RelativeHeightModelConstructionPart2
public import P.Arithmetic.R.RelativeHeightModelAssemblyPart2

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

theorem point_model_from_relative_height_bounds : ArithmeticCore.V.FourPointHypotheses.boundedSpecializationStep :=
  ArithmeticCore.V.FourPointHypotheses.point_model_from_monic_generator relation_lift specialized_relation relative_height_model

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

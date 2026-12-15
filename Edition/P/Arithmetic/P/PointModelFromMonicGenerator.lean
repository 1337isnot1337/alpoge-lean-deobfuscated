/- Reading edition
Combines regular system lifting, bounded specialized relations, and the relative height
model to establish the point model conclusion from a bounded monic generator.
-/

module
public import P.Arithmetic.R.RegularSystemLiftingBySpecialization
public import P.Arithmetic.S.SpecializedRelationHeightBound
public import P.Arithmetic.R.RelativeHeightModelConstruction
public import P.Arithmetic.R.RelativeHeightModelAssembly

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

theorem point_model_from_relative_height_bounds : ArithmeticCore.V.FourPointHypotheses.boundedSpecializationStep :=
  ArithmeticCore.V.FourPointHypotheses.point_model_from_monic_generator relation_lift specialized_relation relative_height_model

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

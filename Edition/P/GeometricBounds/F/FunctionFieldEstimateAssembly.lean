/- Reading edition
Combines the pole dimension estimate, the ideal dimension formula, and the function field
reconstruction argument into a single collection of results.
-/

import P.GeometricBounds.I.IdealPoleDimensionFormula
import P.GeometricBounds.D.DimensionBoundsForLaurentPoleFiltrations
import P.GeometricBounds.R.RegularFunctionsAndFieldReconstruction
import P.GeometricBounds.P.PoleBoundedDimensionLowerBound

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  slope := pole_bounded_finrank_bounds
  hCurve3 := ideal_dimension_from_cells
  riemann_roch_genus_realization := genus_realization_of_inputs

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension

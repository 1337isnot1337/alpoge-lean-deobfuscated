/- Reading edition
Combines the dimension estimates and rational place results to recover function fields
from pointed curves while preserving good reduction at finite places.
-/

import P.GeometricBounds.A.AuxiliaryParameterAssembly
import P.GeometricBounds.G.GoodReductionFromLaurentModels
import P.GeometricBounds.F.FunctionFieldEstimateAssembly
import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundlePart2

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
open Genus2.LaurentFiltrations (gradedFamily)

theorem riemann_roch_genus_realization : RiemannRochGenusRealization := slope_one_ingredients.top gradedFamily Field.slope_one_ingredients.closure (Field.slope_one_ingredients.place_properties Field.slope_one_ingredients.closure)

theorem pointed_curve_field_realization : PointedCurveFieldRealization := pointed_curve_realization_of_field gradedFamily (Genus2.Scheme2.slope_one_ingredients.centeredComb gradedFamily) riemann_roch_genus_realization

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension

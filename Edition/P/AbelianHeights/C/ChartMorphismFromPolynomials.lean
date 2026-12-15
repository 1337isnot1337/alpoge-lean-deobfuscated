/- Reading edition
Assembles the fraction specification, point data and polynomial morphism existence results
into the statement that homogeneous polynomial maps induce chart morphisms of projective
models.
-/

import P.AbelianHeights.P.PolynomialMapsOfProjectiveModels
import P.AbelianHeights.P.ProjectivePointCoordinates

namespace ArithmeticCore.AbelianHeights2.Semistable2

theorem chart_morphism_from_polys_holds : chartMorphismFromPolys := chartMorphismFromPolys.of_point_description_and_morphism chartMorphismFromPolys.points2 chartMorphismFromPolys.polynomial_map_morphism_exists

end ArithmeticCore.AbelianHeights2.Semistable2

/- Reading edition
Combines a Mordell height bound, an auxiliary model construction and a height estimate
from the model to derive the source Siegel statement.
-/

import P.Arithmetic.M.MordellSourceFromHeightBound
import P.Arithmetic.E.ExplicitExponentReductionForSiegel
import P.Arithmetic.A.AuxiliaryModelForSiegelBounds
import P.Arithmetic.M.ModelHeightBoundAssembly

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds

theorem siegelProof : sourceSiegel := siegel_of_mordell_and_model_bounds uniform_witt_vanishing_holds exists_siegel_model_of_generators s_integral_point_height_bound

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds

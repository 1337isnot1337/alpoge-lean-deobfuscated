/- Reading edition
Combines the base hypothesis and two auxiliary estimates to establish the scheme
formulation of the Bogomolov–Miyaoka–Yau inequality component.
-/

import P.SurfaceInequalities.A.ArithmeticHeightBoundStatements
import P.SurfaceInequalities.L.LocalModelsFromNullstellensatzWitnesses
import P.SurfaceInequalities.F.FormalSmoothnessUnderBaseChange
import P.SurfaceInequalities.G.GeometricFiberLocalModels

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

open bmy_inequality_of_estimates in
theorem bmy_inequality_of_estimates (k : GaloisBasis) (hN : NodeIdentities2) (thirdInput3 : SchemeNodeMatchesAlgebraic) : FibreIdentities2 := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, geometrically_reduced_of_smooth_or_nodal f h4, toImportedCharts k h1 h4⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

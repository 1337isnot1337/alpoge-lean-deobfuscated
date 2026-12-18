/- Reading edition
Proves the fibre criterion for adapted models. In the reverse implication,
smooth or nodal geometric fibres give reducedness and the required charts.
-/

import P.SurfaceInequalities.A.ArithmeticHeightBoundStatements
import P.SurfaceInequalities.L.LocalModelsFromNullstellensatzWitnesses
import P.SurfaceInequalities.F.FormalSmoothnessUnderBaseChange
import P.SurfaceInequalities.G.GeometricFiberLocalModels

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

open fibre_identities_of_node_criteria in
theorem fibre_identities_of_node_criteria (k : GaloisBasis) (hN : NodeIdentities2) (thirdInput3 : SchemeNodeMatchesAlgebraic) : FibreIdentities2 := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, geometrically_reduced_of_smooth_or_nodal f h4, toImportedCharts k h1 h4⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

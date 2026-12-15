/- Reading edition
Combines the main smooth hypersurface statement with three groups of inputs to derive
finiteness, effective estimates, the Szpiro bound, and companion conclusions.
-/

import P.Hypersurfaces.E.ExplicitHeightBoundInputs
import P.Hypersurfaces.G.GoodReductionAndFinitenessStatements
import P.Hypersurfaces.L.LogarithmicTensorExistenceStatement

namespace SmoothHypersurfaces2

theorem assemble_hypersurface_results (hm : ExistsInvariantFormMetric) (l : FrameImplications) (g : SpecializationInputs) (x : ReductionImplications) : SIntegralOrbitFiniteness ∧ SIntegralFormHeightBound ∧ IntegerFormCoefficientBound ∧
    Quantitative2.Szpiro2 ∧ Quantitative2.EquivalentFormFiniteness ∧ Quantitative2.GeometricOrbitFiniteness ∧ Quantitative2.AlgebraicOrIndependentLogForms :=
  have h := main_results_of_explicit_bounds hm l g x explicit_bounds_of_ingredients
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2.2, h.2.1⟩

end SmoothHypersurfaces2

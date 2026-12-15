/- Reading edition
Combines complex linear pullback facts, contraction identities and ∂̄ identities to
establish the chart operator identities, using local Kähler primitives and Wirtinger
characterizations.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.W.WirtingerDerivativeOperatorIdentities

namespace ProjectiveVarieties2.OperatorModel

theorem chart_operator_identities_of_inputs : ComplexLinearPullFacts → ContractionIdentities → DelBarIdentities → chartOperatorIdentities := fun _ _ dl _ _ _ _ _ G => ⟨ModelFacts.distancePotential G dl, fun _ _ _ _ _ => ModelFacts.differentiableAt_complex_iff_dbar_eq_zero, fun _ _ => ModelFacts.differentiableAt_complex_iff_antilinear_zero⟩

end ProjectiveVarieties2.OperatorModel

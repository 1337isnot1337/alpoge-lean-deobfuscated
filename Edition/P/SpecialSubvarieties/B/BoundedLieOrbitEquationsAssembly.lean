/- Reading edition
Derives bounded Lie orbit equations by combining explicit tower inputs, imported results
and the coordinate Lie estimate.
-/

import P.SpecialSubvarieties.C.CountingToAnalyticCurveAssembly
import P.SpecialSubvarieties.H.HomogeneousEliminationAndDefinability

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem htSpec : BoundedLieOrbitEquations :=
  ProjectiveVarieties2.htSpec GrowthBounds.smul_up_eq_self GrowthBounds.J.dyadic_theta_frame (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) GrowthBounds.C.analytic_curve_selection_holds coordinateLieEstimate_holds hWeight4.alg uniformThetaBounds_holds countingToAnalyticCurve_holds
    (countingCurve_statement_holds countingToAnalyticCurve_holds)

end ZilberPink3.J

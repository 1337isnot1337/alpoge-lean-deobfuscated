/- Reading edition
Derives a further combined statement from the polynomial cut statement by feeding it,
together with many component results, into a general assembly lemma.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.SpecialSubvarieties.F.FiniteDegreeReductionAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem hb (e : BoundedThetaChartEquations) : FiniteDegreeReductionBound :=
  matrixTracedHeight.hOneLe12 (prelim_auxiliary_hypothesis ⟨⟩) (lambda_bounds_hold ⟨⟩) (analytic_uniformization_lie_base ⟨⟩) (uniformization_jacobian_cube ⟨⟩) (lie_analytic_dvd_input ⟨⟩) (lie_analytic_extension ⟨⟩)
    (jacobi_group_lift ⟨⟩) (mixed_coordinate_statement ⟨⟩) (mumford_tate_algebra ⟨⟩) (optimal_infinitesimal_action_minors ⟨⟩) (optimal_component_count ⟨⟩) (global_sections ⟨⟩)
    uniformThetaBounds_holds hPowLe15.good e linearFormsHeightBound_holds height_bound_of_global_sections inv2

end ZilberPink3.J

/- Reading edition
Combines bounded theta chart equations with bounded Lie orbit equations, plus fixed
certificate and uniform-orbit inputs, to produce the full bundle of combined hypotheses.
-/

import P.SpecialSubvarieties.C.CombinedHypothesesBundle
import P.SpecialSubvarieties.B.BoundedLieDecompositionAssembly
import P.SpecialSubvarieties.U.UniformOrbitBoundAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem combined_hypotheses_of_equations (e : BoundedThetaChartEquations) (t : BoundedLieOrbitEquations) : CombinedHypotheses := combined_hypotheses_of_inputs e t certificateBoxes uniform_orbit_bound_holds

end ZilberPink3.J

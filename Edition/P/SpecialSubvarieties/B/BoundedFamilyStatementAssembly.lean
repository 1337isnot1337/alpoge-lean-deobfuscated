/- Reading edition
Derives a bounded family statement from the counting to analytic curve hypothesis, uniform
theta bounds and the level seven distance bundle.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.F.FinalCountingAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem bounded_family_statement_holds (c : CountingToAnalyticCurve) : LiftedCountingEstimates :=
  MixedShimura2.SymmetricOrbitExtensions.main_counting_assembly (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) N.siegel_reduction_bounds uniformThetaBounds_holds c hPowLe15.alg hPowLe15.jump2 hPowLe15.aevalTower_aeval_scaled lieEquationEstimate_holds

end ZilberPink3.J

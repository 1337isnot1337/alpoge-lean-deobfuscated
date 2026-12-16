/- Reading edition
Combines stabilizer estimates, domain automorphism properties, growth bounds and auxiliary
coordinate data to obtain a uniform bound for pairs of period domains.
-/

import P.SpecialPoints.U.UniformSubspaceAndHomomorphismBounds
import P.SpecialPoints.U.UniformBoundsForPairedPeriodData
import P.SpecialPoints.A.AckermannLevelLowerBounds

set_option autoImplicit false
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 J
theorem paired_domain_bound_of_theta_data {F : ℕ → ℕ} {S : Scheme2} (ty : GeometricPointStabilizers.TorusDecompositionFacts) (el : GeometricPointStabilizers.uniformPointStabilizerBound) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (minLie : PureShimura2.F.MinimalLieDomainProperties) (idealUnit : Siegel2.F.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (ul : GeometricPointStabilizers.ChartPointLiftsAlongMorphism)
    (coordForm : GeometricPointStabilizers.ModularFormSpaceAxioms) (fr : explicitStabilizerConstants) (g : MonotoneWithAckermannLowerBound F) (hMulBound7 : J.DominatesAckEight F) (hDist7 : mainStatement F) (ws : X.uniformAuxiliaryCoordinateData F S) : uniformPairedDomainBound (hxPolar (hxPolar F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := exists_bounded_pairedDomainWitness ty el approximate_nilpotent_ad_exp minLie idealUnit cn ul coordForm fr g hMulBound7 c.to_combined_input (hDist7 D R _ (hcLe2 c) le_rfl).1 (hDist7 D' R _ (hcLe2 c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((le_ground_apply g R).trans a)) b d).exceptionRateNNReal
  exact ⟨n, l.trans ((iterate_le_iterate_of_le32 g R 2 99).trans (ground_le_iterate99 (ground_iterate99 g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (le_ground_apply g R'))).up
    (((ground_iterate99 g).mono (ground_le_iterate99 g R')).trans (iterate_le_iterate_of_le32 (ground_iterate99 g) R' 2 99))⟩
end PureShimuraBounds2.EffectiveStabilizerBounds
